"""Compile, replay and check the mathematical source modules using Lean 4.36."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


root = Path(__file__).resolve().parent
entry = "Milestones"
goals = ['Wedge.Onsets.maxima', 'Wedge.Wide.unbounded', 'Wedge.Joined.family', 'Wedge.Joined.combine']


def require(check, detail):
    if not check:
        raise RuntimeError(detail)


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--bin", type=Path, help="Lean 4.36.0 bin directory with lean and leanchecker")
args = parser.parse_args()
env = {k: v for k, v in os.environ.items() if not k.upper().startswith(("LEAN_", "LAKE_"))}
if args.bin:
    env["PATH"] = str(args.bin.resolve()) + os.pathsep + env["PATH"]
env["ELAN_TOOLCHAIN"] = (root / "lean-toolchain").read_text(encoding="utf8").strip()
env["LEAN_NUM_THREADS"] = "1"
lean = shutil.which("lean", path=env["PATH"])
checker = shutil.which("leanchecker", path=env["PATH"])
require(lean and checker, "Select a Lean 4.36.0 installation with --bin.")
order = []


def visit(mod):
    if mod in ("Init", "Std") or mod in order:
        return
    require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", mod), mod)
    data = (root / (mod + ".lean")).read_text(encoding="utf-8-sig")
    for dep in re.findall(r"^import (\S+)", data, re.MULTILINE):
        visit(dep)
    order.append(mod)


def run(*cmd):
    p = subprocess.run(cmd, cwd=work, env=env, capture_output=True)
    text = (p.stdout + p.stderr).decode("utf8", "replace").replace("\r", "")
    require(p.returncode == 0 and not re.search(r"warning:|error:|PANIC|sorryAx|uncaught exception", text),
            f"{cmd}\n{text[-3500:]}")
    return text


visit(entry)
with tempfile.TemporaryDirectory(prefix="proofs-") as tmp:
    work = Path(tmp)
    env["LEAN_PATH"] = tmp
    ver = run(lean, "--version").strip()
    print(ver, flush=True)
    require("4.36.0," in ver and "611c117bfaf7" in ver, ver)
    opts = [lean, "-j1", "-DwarningAsError=true"]
    for i, mod in enumerate(order, 1):
        filename = mod + ".lean"
        shutil.copyfile(root / filename, work / filename)
        print(f"[{i}/{len(order)}] {mod}", flush=True)
        run(*opts, "-o", mod + ".olean", filename)
    queries = "import " + entry + "\n" + "".join("#check " + g + "\n#print axioms " + g + "\n" for g in goals)
    (work / "Audit.lean").write_text(queries, encoding="utf8")
    print(run(*opts, "Audit.lean"), flush=True)
    log = run(*opts, "--run", root / "Replay.lean", entry, *order)
    for name in goals:
        require("\nREPLAY " + name + "\n" in log, f"Missing replay for {name}")
    last = log.strip().splitlines()[-1]
    require(last.startswith(f"PASS modules={len(order)} "), last)
    print(last, flush=True)
    print("Distinct declarations", len(re.findall(r"^REPLAY ", log, re.MULTILINE)), flush=True)
    print("Fresh check", flush=True)
    result = run(checker, "--fresh", "--verbose", entry)
    require("replaying " + entry + " with --fresh" in result, result[-1000:])
    print("PASS leanchecker --fresh")
