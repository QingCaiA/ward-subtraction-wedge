"""Compile and audit the entire proof from text, then replay it in a new kernel."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse
import os
import re
import subprocess
import tempfile
import sys

sys.stdout.reconfigure(encoding='utf-8')

ROOT = Path(__file__).resolve().parent
MODULES = ("Data Rows Game Residues First Moving Contact Burst Rest Repeat Transfer "
           "Formula Primitive Onsets Windows Short Envelope Records Results Families").split()
LEAN_ID = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
BANNED = re.compile(r"\b(?:admit|sorry|sorryAx|axiom|unsafe|extern|implemented_by|"
                    r"native_decide|run_tac|run_cmd|trustCompiler|skipKernelTC)\b")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--record", action="store_true", help="write verification.txt after success")
args = parser.parse_args()
transcript = []


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def log(line):
    print(line, flush=True)
    transcript.append(line)


def command(*argv):
    log("> " + " ".join(argv))
    proc = subprocess.run(argv, cwd=scratch, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8")
    text = proc.stdout.strip()
    if text:
        log(text)
    log("status = %d" % proc.returncode)
    require(proc.returncode == 0 and not re.search(r"\b(?:error|warning):", text),
            "verification failed")
    return text


def declarations(text):
    """The proof uses named namespaces and one declaration per line start."""
    stack = []
    for line in text.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        if line.startswith("end "):
            require(stack.pop() == line.split()[1], line)
        match = re.match(r"^(theorem|def|structure)\s+(\w+)", line)
        if match:
            yield match[1], ".".join(stack + [match[2]])
    require(not stack, "namespace balance")


def copy_source(filename):
    data = (ROOT / filename).read_bytes().replace(b"\r\n", b"\n")
    (scratch / filename).write_bytes(data)
    log(f"{sha256(data).hexdigest()}  {filename}")
    return data.decode("utf-8")


with tempfile.TemporaryDirectory(prefix="wedge-") as tmp:
    scratch = Path(tmp)
    env = dict(os.environ, LEAN_PATH=tmp, LEAN_NUM_THREADS="1")
    for key in ("LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    log("SHA-256 on LF-normalized source files")
    require(copy_source("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "pin changed")
    require(LEAN_ID in command("lean", "--version"), "Lean toolchain mismatch")
    require({p.stem for p in ROOT.glob("*.lean")} == set(MODULES), "module inventory mismatch")
    decls = []
    closure = {"Std"}
    for mod in MODULES:
        text = copy_source(mod + ".lean")
        require(not BANNED.search(text), mod + ": unexpected declaration or tactic")
        for line in text.splitlines():
            if line.startswith("set_option "):
                require(line.startswith("set_option maxHeartbeats "), line)
            if line.startswith("import "):
                require(line.split(" ", 1)[1] in closure, line)
        closure.add(mod)
        decls.extend(declarations(text))
    for mod in MODULES:
        command("lean", "-j1", "-DwarningAsError=true", "-o", mod + ".olean", mod + ".lean")
    names = [name for kind, name in decls]
    require(len(names) == len(set(names)), "duplicate audit entry")
    audit = "import Families\n"
    for name in names:
        audit += f"#check {name}\n#print axioms {name}\n"
    (scratch / "Inventory.lean").write_text(audit, encoding="utf-8")
    log("Public types and transitive axiom sets in dependency order")
    output = command("lean", "-j1", "-DwarningAsError=true", "Inventory.lean")
    pattern = r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$"
    reports = re.findall(pattern, output, re.M)
    require([name for name, axioms in reports] == names, "incomplete audit")
    for name, axioms in reports:
        require(not axioms or set(re.split(r",\s*", axioms)) <= ALLOWED, name + " " + axioms)
    counts = Counter(kind for kind, name in decls)
    log(f"PASS {len(MODULES)} modules, {len(names)} declarations, {dict(counts)}")
    log("Allowed axioms: " + ", ".join(sorted(ALLOWED)))
    replay = command("leanchecker", "--fresh", "--verbose", "Families")
    require("replaying Families with --fresh" in replay, "missing replay")
    log("PASS fresh kernel replay including all project imports")
    if args.record:
        (ROOT / "verification.txt").write_bytes(("\n".join(transcript) + "\n").encode("utf-8"))
