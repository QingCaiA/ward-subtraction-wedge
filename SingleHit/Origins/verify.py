"""Run with python -B -X utf8 verify.py --build NEW_DIRECTORY [--stage parent|finish].
Both the monolithic and the staged run begin in a previously nonexistent build directory.
Do not run under -O. Optional environment R41_LEAN points to Lean 4.36.0 lean.exe."""
from pathlib import Path
import re,json,sys,os,subprocess as sp,hashlib,gzip,collections,datetime,time,ctypes,argparse,shutil
r=Path(__file__).resolve().parent
exe=Path(os.environ.get('R41_LEAN','lean.exe')).resolve()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_bytes())
def save(p,x):p.write_text(json.dumps(x,ensure_ascii=False,indent=1),encoding='utf8',newline='\n')
def stamp():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def free():
 a=(ctypes.c_ulonglong*8)();a[0]=64
 if os.name=='nt' and ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(a)):return a[2]//1048576
 return 50000
def guard(b,m):
 if not b:raise ValueError(m)
def main():
 guard(__debug__,'optimization forbidden')
 pa=argparse.ArgumentParser(description=__doc__)
 pa.add_argument('--build',type=Path,required=True)
 pa.add_argument('--stage',choices=['all','parent','finish'],default='all')
 a=pa.parse_args()
 w=a.build.resolve()
 if a.stage!='finish':w.mkdir(parents=True,exist_ok=False)
 env=dict(os.environ,LEAN_PATH=str(w),LEAN_NUM_THREADS='1')
 env['PATH']=str(exe.parent)+os.pathsep+env['PATH']
 for k in ('LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTIONS','LEAN_OPTS','LEAN_ABORT_ON_PANIC'):env.pop(k,None)
 prior=read(r/'Baseline/receipt.json');parents=read(r/'Baseline/modules.json')
 assert len(parents)==len(set(parents))==213 and parents[-1]=='CycleMain'
 root='OriginMain'
 args=['-j1','-s131072','-DwarningAsError=true','-DElab.async=false']
 meta=dict(start=stamp(),build=str(w),distribution=sha(r/'support/distribution.sha256'),toolchain=sha(r/'support/toolchain.py'),
           lean=sha(exe),leanchecker=sha(exe.parent/'leanchecker.exe'),script=sha(Path(__file__)),calls=[],modules={})
 manifest=w/'parent.json'
 if a.stage=='finish':
  p=read(manifest)
  for k in ('build','distribution','toolchain','lean','leanchecker','script'):assert p[k]==meta[k],k
  assert list(p['modules'])==parents
  assert {f.name for f in w.iterdir() if f.suffix in ['.lean','.olean']}=={x+y for x in parents for y in ['.lean','.olean']}
  meta=p
 def call(*args,tool=exe):
  limit=5800 if '--run' in args else 3500
  while free()<limit:time.sleep(4)
  s=time.monotonic()
  p=sp.run([tool,*args],cwd=w,env=env,encoding='utf8',capture_output=True)
  meta['calls'].append([tool.name,*args,p.returncode,round(time.monotonic()-s,3)])
  if p.returncode or p.stderr.strip() or re.search(r'error:|warning:|panic|uncaught exception|sorryAx|failed to replay',p.stdout,re.I):
   save(w/'failed.json',meta);(w/'errors.log').write_text(p.stdout+'\n'+p.stderr,encoding='utf8')
   raise RuntimeError((args[:8],p.returncode,p.stdout[:900],p.stderr[:800]))
  return p.stdout
 sys.path.insert(0,str(r/'support'));import toolchain
 assert Path(toolchain.__file__).resolve()==r/'support/toolchain.py'
 meta['version']=call('--version').strip()
 assert meta['version']==prior['version'] and meta['lean']==prior['tool'] and '4.36.0' in meta['version']
 meta['lock']=toolchain.check(exe.parent,r/'support/distribution.sha256')
 print(meta['version'],meta['lock'],flush=True)
 def src(m):return r/('support' if m in parents or m=='Replay' else 'Lean')/(m+'.lean')
 def build(m):
  f=src(m);t=w/f.name
  s=f.read_text('utf8')
  if m in parents: assert sha(f)==prior['modules'][m]['src'],m
  if m in meta['modules']:
   assert sha(f)==sha(t)==meta['modules'][m]['src'] and sha(t.with_suffix('.olean'))==meta['modules'][m]['obj']
   return
  assert not re.search(r'\b(unsafe|partial|axiom|admit|sorry|sorryAx|native_decide|ofReduce\w*|implemented_by|skipKernelTC|run_tac|run_cmd|extern|trustCompiler|initialize)\b|#(?:eval|run)',s),m
  for d in re.findall(r'^import +([\w.]+)',s,re.M):assert d in meta['modules'] or d=='Std',(m,d)
  shutil.copyfile(f,t);assert sha(t)==sha(f)
  output=call(*args,'-o',m+'.olean',m+'.lean')
  meta['modules'][m]=dict(src=sha(t),obj=sha(t.with_suffix('.olean')),stdout=output)
  print('BUILT',m,flush=True)
 for m in parents: build(m)
 if a.stage=='parent':
  save(manifest,meta)
  print('PASS parent closure',len(parents));return
 new=read(r/'added.json');mods=parents+new
 assert new[-1]==root and len(mods)==len(set(mods))
 assert set(mods)=={f.stem for k in ('support','Lean') for f in (r/k).glob('*.lean') if f.stem!='Replay'}
 names=[]
 for m in new:
  build(m)
  ns=[]
  for line in src(m).read_text('utf8').splitlines():
   if line.startswith('namespace '):ns.append(line.split()[1])
   if line.startswith('end '):assert ns.pop()==line.split()[1]
   if line.startswith('theorem '):names.append('.'.join([*ns,line.split()[1]]))
  assert not ns
 assert len(set(names))==len(names) and len(names)>15
 shutil.copyfile(src('Replay'),w/'Replay.lean')
 meta['replay_source']=sha(src('Replay'))
 result=call(*args,'--run','Replay.lean',root,*mods)
 def log(z,data):
  (w/(z+'.gz')).write_bytes(gzip.compress(data.encode('utf8'),mtime=0))
  meta[z]=sha(w/(z+'.gz'))
 log('kernel.log',result)
 lines=result.splitlines()
 assert lines[-1].startswith('PASS kernel replay: '+str(len(mods))+' modules,')
 assert [l.split()[1] for l in lines if l.startswith('BATCH ')]==mods
 slot=collections.Counter(l.split()[-1] for l in lines if l.startswith('SLOT '))
 copied=collections.Counter(l.split()[-1] for l in lines if l.startswith('RECHECK '))
 unique=[l[7:] for l in lines if l.startswith('REPLAY ')]
 assert collections.Counter(unique)+copied==slot and len(unique)==len(set(unique))==len(slot)
 assert all(x in slot for x in names)
 meta['kernel']=dict(passline=lines[-1],entries=sum(slot.values()),unique=len(unique),copies=sum(copied.values()),theorems=sum(l.startswith('THM ') for l in lines))
 print(meta['kernel'],flush=True)
 checker=call('--fresh','--verbose',root,tool=exe.parent/'leanchecker.exe')
 assert 'replaying '+root+' with --fresh' in checker
 log('checker.log',checker);print('PASS official leanchecker',flush=True)
 query='import '+root+'\n'+''.join('#print '+n+'\n' for n in read(r/'definitions.json'))+''.join('#check '+n+'\n#print axioms '+n+'\n' for n in names)
 (w/'ReadBack.lean').write_text(query,encoding='utf8',newline='\n')
 out=call(*args,'ReadBack.lean')
 ids=re.findall(r"'(Wedge\.[^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",out)
 assert [i[0] for i in ids]==names and all(set(ax.split(', '))<={'propext','Classical.choice','Quot.sound',''} for _,ax in ids)
 (w/'statements.txt').write_text(out,encoding='utf8',newline='\n')
 meta['statements']=sha(w/'statements.txt');meta['named']=names
 for m in mods:
  assert sha(src(m))==sha(w/(m+'.lean'))==meta['modules'][m]['src']
  assert sha(w/(m+'.olean'))==meta['modules'][m]['obj']
 assert sha(src('Replay'))==sha(w/'Replay.lean')==meta['replay_source']
 assert meta['script']==sha(Path(__file__))
 meta['end']=stamp()
 save(w/'receipt.json',meta);print('PASS',len(names),'theorems',meta['statements'],flush=True)
if __name__=='__main__':main()

