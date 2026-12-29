"""Build the source-only project with Lean 4.36.0. All selected entry points are real imports."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import contextlib, argparse, os, re, shutil, subprocess, sys, tempfile, time, datetime
ROOT = Path(__file__).resolve().parent
PIN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
ALLOW = {'propext', 'Classical.choice', 'Quot.sound'}
BAN = re.compile(r'\b(?:axiom|sorry|admit|sorryAx|native_decide|ofReduce\w*|unsafe|extern|'
                 r'implemented_by|partial|run_cmd|run_tac|skipKernelTC|trustCompiler|'
                 r'opaque|nonrec|initialize|macro|elab|by_decide)\b|#(?:eval|reduce|run)')
ENTRY = 'WardHalf'
PROOFS=['Wedge.Play.clashStep', 'Wedge.Play.sharedForces', 'Wedge.Param.twoFamilies', 'Wedge.Half.joint', 'Wedge.Half.noEven', 'Wedge.Half.obstruction', 'Wedge.Half.ordinary', 'Wedge.Half.table', 'Wedge.Half.legalSample', 'Wedge.Fan.rowLaw', 'Wedge.Fan.exactStart', 'Wedge.Fan.phase', 'Wedge.Fan.identify', 'Wedge.Fan.complete', 'Wedge.Fan.highRule', 'Wedge.Fan.nimSharp', 'Wedge.Fan.solve']
MODS = """Data Rows Game Input Windows Flux Reverse States Finite Periods Masks Line Orientation Local Spread Orbit Gate Barrier Return Residues First Moving Contact Burst Transfer Formula Lower Classification Rect Two Crossing Fork Colors Sum Support Blocks Project Branch Traces Collision Results Parents Intervals Columns Slices Coverage Arithmetic Traffic Corridor Bounded Horizon Polynomial Divisors Cycles Witness Final Ledger Density Saturation Opening Quotas Necklace Turn Lift Boundary Port Signed Span Latch Immortal Frontier GapFill Interior Terminal InputOrder Intersect Branches Passage Parallel NoGap DoubleHit EveryTurn Slab Across FullWindow Corner TwoWindow ExitTest WindowResult Sharp R41Main Copies CopyFork ChangeGraph Carry CommonFuture SpreadTail ClosedPair OnePeriod Origins DelayBound TwoMarks StretchSG StretchExact SeedData Riser LocalSigns ExpansionResult NamedFamily AreaA AreaH AreaB StripA StripH StripB AreaH2 Cones ContactBound SingleMain TurnsAtSum SoloBound MiddlePhase EitherTurn EitherWindow EitherMesh ShiftWitness WindowBands FlashCut Portals GateBound BranchCapacity FiveMain FiveCheck MarkRoad MiddleRoots MiddleCut TipCount OuterRoots OuterCut OuterBound SmallAccess SmallStrip SmallCount BranchStrip PrimeStrip WardStrip JointRoad JointRow JointCopies FanData FanShift FanRim FanRow FanFront FanBack FanArc AxisStart FanPeriod FanEdge FanFull FanColor FanHue FanHigh FanMismatch FanSG HalfTable WardHalf""".split()
def ensure(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def log(s):
    print(s,flush=True)
    if record:
        record.write(s+'\n')
        record.flush()

def clone(f):
    data=(ROOT/f).read_bytes().replace(b'\r\n',b'\n')
    log(sha256(data).hexdigest()+'  '+f)
    (tmp/Path(f).name).write_bytes(data)
    return data.decode('utf8')

def free_mb():
    if os.name!='nt':return -1
    import ctypes
    data=(ctypes.c_ulonglong*8)()
    data[0]=64
    ensure(ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(data)), 'memory reading failed')
    return data[2]//1048576

def memory_mb(proc):
    if os.name!='nt':return -1
    import ctypes
    class Entries(ctypes.Structure):
        _fields_=[('size',ctypes.c_uint32),('faults',ctypes.c_uint32)]+[(k,ctypes.c_size_t)
           for k in ['PeakWorkingSet','WorkingSet','QPeakPaged','QPaged','QPeakNon','QNon','Pagefile','PeakPage','PrivateUsage']]
    info=Entries()
    info.size=ctypes.sizeof(info)
    if not ctypes.windll.psapi.GetProcessMemoryInfo(ctypes.c_void_p(int(proc._handle)),ctypes.byref(info),info.size):
        if proc.poll() is not None:return -1
        raise RuntimeError('process memory reading failed')
    return info.PrivateUsage//1048576

def call_monitored(cmd,wd,environment):
    initial=free_mb()
    low=initial
    high=-1
    with tempfile.TemporaryFile(dir=wd) as output:
        with subprocess.Popen(cmd,cwd=wd,env=environment,stdout=output,stderr=subprocess.STDOUT) as p:
            try:
                while p.poll() is None:
                    low=min(low,free_mb())
                    high=max(high,memory_mb(p))
                    if high>5500 or 0<=low<5100:
                        raise RuntimeError(f'memory guard, child private MiB={high} free MiB={low}')
                    try:p.wait(timeout=1)
                    except subprocess.TimeoutExpired:pass
            finally:
                if p.poll() is None:
                    p.terminate()
                    p.wait()
        output.seek(0)
        stream=output.read().decode('utf8').replace('\r\n','\n')
    return subprocess.CompletedProcess(cmd,p.returncode,stream),low,high


def guarded_run(cmd):
    target=9000 if '--run' in cmd or cmd[0]=='leanchecker' else 7400
    for attempt in range(1,31):
        waited=0
        avail=free_mb()
        while 0<=avail<target:
            if waited%60==0:
                log(f'WAIT free MiB={avail} want={target} elapsed={waited}')
            time.sleep(4)
            waited+=4
            avail=free_mb()
        try:
            return call_monitored(cmd,tmp,env)
        except RuntimeError as err:
            if not str(err).startswith('memory guard,') or 'child private MiB=' not in str(err):
                raise
            high=int(str(err).split('private MiB=')[1].split()[0])
            if high>5500:
                raise
            log(f'RETRY attempt={attempt} {err} same command, no output accepted')
            time.sleep(5)
    raise RuntimeError('memory retries exhausted')

def run(*cmd):
    log('> '+' '.join(cmd))
    start=time.monotonic()
    p,low,high=guarded_run(cmd)
    log(f'min free MiB={low} peak sampled private MiB={high}')
    s=p.stdout.strip()
    if s: log(s)
    log('exit=%d seconds=%.2f'%(p.returncode,time.monotonic()-start))
    ensure(not p.returncode and not re.search(r'\b(?:error|warning)(?:\([^)]*\))?:',s),'command failed')
    return s

def allowed(group):
    return {x.strip() for x in (group or '').split(',') if x.strip()}

def theorem_list(src):
    stack=[]
    for line in src.splitlines():
        if line.startswith('namespace '):
            stack.append(line.split()[1])
        if line.startswith('end '):
            ensure(stack.pop()==line.split()[1],line)
        m=re.match(r'^(private )?theorem (\S+)',line)
        if m:
            yield bool(m[1]),'.'.join(stack+[m[2]])
    ensure(not stack,'namespace stack')

def verify():
    log('UTC '+datetime.datetime.now(datetime.timezone.utc).isoformat())
    log('R41 single-hit partial classification. Root '+ENTRY+'; STRIP baseline 146.')
    log('Isolated empty temporary build. LF-normalized SHA-256. Lean threads 1.')
    ensure(not list(tmp.iterdir()),'scratch not empty')
    ensure(set(x.stem for x in ROOT.glob('*.lean'))==set(MODS),'inventory mismatch')
    ensure({p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*.lean')} ==
           {m+'.lean' for m in MODS} | {'audit/Replay.lean','audit/Proofs.lean'},'extra sources')
    ensure(clone('lean-toolchain').strip()=='leanprover/lean4:v4.36.0','toolchain pin')
    clone('audit/Replay.lean')
    clone('audit/Proofs.lean')
    sys.path.insert(0,str(ROOT/'audit'))
    import toolchain
    lock=ROOT/'audit'/'distribution.sha256'
    log(toolchain.check(bindir,lock))
    pins=(ROOT/'source.lock').read_text('utf8')
    paths=[m+'.lean' for m in MODS]+['lean-toolchain','audit/Replay.lean','audit/Proofs.lean','verify.py','audit/toolchain.py','audit/distribution.sha256','audit/parent.lock','audit/prior.tsv']
    live=''.join(sha256((ROOT/x).read_bytes().replace(b'\r\n',b'\n')).hexdigest()+'  '+x+'\n'for x in paths)
    ensure(pins==live,'source pin mismatch')
    log('SOURCE LOCK '+sha256(live.encode()).hexdigest())
    log('LEAN_PATH=<new empty build only> LEAN_NUM_THREADS='+env['LEAN_NUM_THREADS'])
    ensure(''.join(l for l in live.splitlines(True) if l.split('  ')[-1].strip().removesuffix('.lean') in MODS[:146])==(ROOT/'audit/parent.lock').read_text('utf8'),'parent source')
    log(sha256(Path(__file__).read_bytes().replace(b'\r\n',b'\n')).hexdigest()+'  verify.py')
    version=run('lean','--version')
    ensure('version 4.36.0,' in version and PIN in version,'wrong compiler')
    imports={}
    names=[]
    priv=[]
    for m in MODS:
        src=clone(m+'.lean')
        ensure(not BAN.search(src),'banned term in '+m)
        for line in src.splitlines():
            if line.strip().startswith('set_option '):
                ensure(re.fullmatch(r'set_option (?:maxHeartbeats|maxRecDepth) \d+(?: in)?',line.strip()),line)
        for ispriv,thm in theorem_list(src):
            if ispriv:
                priv.append((m,thm))
            else:
                names.append(thm)
        ensure(all(re.fullmatch(r'import [A-Za-z][A-Za-z0-9]*',l) for l in src.splitlines() if 'import' in l),m+' import form')
        deps=re.findall(r'^import (\w+)$',src,re.M)
        ensure(deps and set(deps)<=set(imports)|{'Std'},m+' import check')
        imports[m]=deps
    todo=[ENTRY]
    seen=set()
    while todo:
        m=todo.pop()
        if m in seen:continue
        seen.add(m)
        todo+=imports.get(m,[])
    ensure(seen==set(MODS)|{'Std'},'incomplete import closure')
    lean=['lean','-j1','-M3400','-DwarningAsError=true']
    pr={}
    for m in MODS:
        built=run(*lean,'-o',m+'.olean',m+'.lean')
        for n,a in re.findall(r"^'(_private[^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",built,re.M):
            ensure(allowed(a)<=ALLOW,'private axiom '+n)
            pr[n]=allowed(a)
    ensure(len(pr)==len(priv),'private report count')
    ensure(len(names)==len(set(names)), 'name collision')
    log(f'SOURCE public={len(names)} private={len(priv)}')
    public='import '+ENTRY+'\n'+''.join('#check '+n+'\n#print axioms '+n+'\n' for n in names)
    (tmp/'Public.lean').write_text(public,encoding='utf8')
    txt=run(*lean,'Public.lean')
    results=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",txt,re.M)
    ensure([n for n,_ in results]==names,'public report coverage')
    for n,group in results:ensure(allowed(group)<=ALLOW,n+' '+group)
    log('PUBLIC PASS '+str(len(names)))
    prf=run(*lean,'Proofs.lean')
    for n in PROOFS:
        ensure(('theorem '+n+' ') in prf or ('theorem '+n+'\n') in prf,'proof output '+n)
    ensure('⋯' not in prf and 'sorry' not in prf and prf.count(':=')>=len(PROOFS),'proof output truncated')
    log('PROOFS PASS '+str(len(PROOFS)))
    txt=run('lean','-j1','-M5200','-DwarningAsError=true','--run','Replay.lean',ENTRY,*MODS)
    ensure('ROOT PASS '+ENTRY in txt, 'entry module not confirmed')
    rows=re.findall(r'^AX (\S+) (.+) #\[([^\]]*)\]$',txt,re.M)
    thms=re.findall(r'^THM (\S+) (.+) #\[([^\]]*)\]$',txt,re.M)
    source={n for _,n,_ in thms}
    ensure(set(names)<=source,'missing named theorem')
    for m,n in priv:
        ensure(any(k==m and nm.startswith('_private.'+m+'.') and nm.endswith('.'+n) for k,nm,_ in thms),'private theorem '+n)
    ensure(set(thms)<=set(rows),'theorem report coverage')
    ensure(pr=={n:allowed(a) for m,n,a in thms if n in pr},'private report comparison')
    log(f'ALL THEOREMS PASS source={len(names)+len(priv)} kernel entries={len(thms)}')
    sizes=re.findall(r'^MODULE (\S+) (\d+)$',txt,re.M)
    check={m:int(n) for m,n in sizes}
    ensure(len(sizes)==len(MODS) and set(check)==set(MODS),'module count')
    ensure(Counter(m for m,_,_ in rows)==check,'module data count')
    slots=re.findall(r'^SLOT (\S+) (\d+) (.+)$',txt,re.M)
    ensure([(m,n) for m,i,n in slots]==[(m,n)for m,n,_ in rows],'slot list')
    for m in MODS:ensure([int(i)for k,i,n in slots if k==m]==list(range(check[m])),'slot sequence '+m)
    log('PHYSICAL SLOTS PASS '+str(len(slots)))
    allnames={n for _,n,_ in rows}
    replays=re.findall(r'^REPLAY (.+)$',txt,re.M)
    total=len(rows)
    copies=re.findall(r'^RECHECK (\S+) (.+)$',txt,re.M)
    ensure(len(allnames)==len(replays) and allnames==set(replays),'unique declaration count')
    ensure(total==len(replays)+len(copies),'physical declaration count')
    ensure(Counter(n for _,n,_ in rows)==Counter(replays+[n for _,n in copies]),'copy replay inventory')
    ensure(len({(m,n) for m,n,_ in rows})==total,'intra-module duplicate')
    ensure(set(copies)<={(m,n) for m,n,_ in rows},'bad physical module')
    ensure(set(names)<=allnames,'entry missing')
    for m,n,group in rows:
        ensure(allowed(group)<=ALLOW,m+' '+n+' '+group)
        if n in names:ensure(allowed(group)==allowed(dict(results)[n]),'axiom mismatch '+n)
    ensure('DELTA '+str(len(allnames)) in txt and
       f'PASS modules={len(MODS)} entries={total} replayed={total}' in txt,'independent replay')
    expected=ROOT/'inventory.tsv'
    actual=''.join(m+'\t'+n+'\t'+','.join(sorted(allowed(a)))+'\n' for m,n,a in sorted(rows))
    if args.freeze:
        ensure(not expected.exists(),'inventory already exists')
        expected.write_text(actual,encoding='utf8',newline='\n')
    ensure(expected.read_text(encoding='utf8')==actual,'inventory drift')
    log('MANIFEST MATCH '+sha256(actual.encode()).hexdigest())
    frozen=(ROOT/'audit/prior.tsv').read_text('utf8')
    ensure(''.join(line for line in actual.splitlines(True)if line.split('\t')[0] in MODS[:146])==frozen,'STRIP inventory changed')
    log('STRIP MANIFEST MATCH '+sha256(frozen.encode()).hexdigest())
    out=run('leanchecker','--fresh','--verbose',ENTRY)
    ensure('replaying '+ENTRY+' with --fresh' in out,'no fresh replay')
    log(toolchain.check(bindir,lock))
    log(f'PASS full project: {len(MODS)} modules / {len(names)} printed / {total} physical / {len(allnames)} unique / {len(copies)} separately replayed copies')
    log('UTC '+datetime.datetime.now(datetime.timezone.utc).isoformat())

if __name__=='__main__':
    sys.stdout.reconfigure(encoding='utf8')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bin',type=Path,help='pinned Lean distribution bin directory')
    parser.add_argument('--log',type=Path)
    parser.add_argument('--build',type=Path,help='create and keep a new, non-existent scratch directory outside project')
    parser.add_argument('--freeze',action='store_true',help='create absent inventory on first acceptance')
    args=parser.parse_args()
    record=args.log.open('x',encoding='utf8',newline='\n') if args.log else None
    if args.build:
        ensure(not args.build.resolve().is_relative_to(ROOT),'scratch must be outside project')
        args.build.mkdir()
    with (contextlib.nullcontext(str(args.build.resolve())) if args.build else tempfile.TemporaryDirectory(prefix='r41-')) as scratch:
        tmp=Path(scratch)
        env=dict(os.environ,LEAN_PATH=scratch,LEAN_NUM_THREADS='1')
        for key in ['LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTS','LEAN_ABORT_ON_PANIC']:
            env.pop(key,None)
        if args.bin:env['PATH']=str(args.bin.resolve())+os.pathsep+env['PATH']
        bindir=Path(shutil.which('lean',path=env['PATH'])).resolve().parent
        ensure(not args.bin or bindir==args.bin.resolve(),'lean path mismatch')
        ensure(Path(shutil.which('leanchecker',path=env['PATH'])).resolve().parent==bindir,'leanchecker path mismatch')
        os.environ['PATH']=env['PATH']
        try:verify()
        except Exception as e:
            log('FAIL '+str(e))
            raise
