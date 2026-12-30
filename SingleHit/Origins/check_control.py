"""Independent clean build of the cyclic negative control only."""
import os,sys,subprocess as sp,gzip,re,time,shutil,collections
from pathlib import Path
from verify import r,exe,free,sha,read,save,stamp
def verify(out):
 assert __debug__
 w=out.resolve();w.mkdir(parents=True,exist_ok=False)
 env=dict(os.environ,LEAN_PATH=str(w),LEAN_NUM_THREADS='1');env['PATH']=str(exe.parent)+os.pathsep+env['PATH']
 for a in ('LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTIONS','LEAN_OPTS','LEAN_ABORT_ON_PANIC'):env.pop(a,None)
 D=read(r/'Baseline/receipt.json')
 mods=['Data','Rows','Game','Windows','Flux','Counter90']
 info=dict(start=stamp(),script=sha(Path(__file__)),base_script=sha(r/'verify.py'),calls=[],modules={},tool=sha(exe),checker=sha(exe.parent/'leanchecker.exe'))
 def call(*argv,tool=exe):
  while free()<5000:time.sleep(3)
  p=sp.run([tool,*argv],env=env,cwd=w,capture_output=True,encoding='utf8')
  info['calls'].append([tool.name,*argv,p.returncode])
  if p.returncode or p.stderr.strip() or re.search(r'error:|warning:|panic|sorryAx|failed to replay',p.stdout,re.I):
   raise RuntimeError((p.returncode,p.stderr[:500],p.stdout[:1000]))
  return p.stdout
 def log(name,z):
  f=w/(name+'.gz');f.write_bytes(gzip.compress(z.encode(),mtime=0));info[name]=sha(f)
 sys.path.insert(0,str(r/'support'));import toolchain
 info['lock']=toolchain.check(exe.parent,r/'support/distribution.sha256')
 info['version']=call('--version').strip();assert info['version']==D['version'] and info['tool']==D['tool']
 args=['-j1','-s131072','-M3500','-DwarningAsError=true','-DElab.async=false']
 for m in mods+['Replay']:
  f=r/('Control' if m in ('Replay','Counter90') else 'support')/(m+'.lean')
  shutil.copyfile(f,w/f.name)
  assert sha(f)==sha(w/f.name)
  if m not in ('Replay','Counter90'):assert sha(f)==D['modules'][m]['src']
  info['modules'][m]=dict(src=sha(f))
  if m=='Replay':continue
  assert not re.search(r'\b(unsafe|partial|axiom|admit|sorry|sorryAx|native_decide|ofReduce\w*|implemented_by|skipKernelTC|run_tac|run_cmd|extern|trustCompiler|initialize)\b|#(?:eval|run)',f.read_text('utf8'))
  z=call(*args,'-o',m+'.olean',m+'.lean')
  info['modules'][m].update(obj=sha(w/(m+'.olean')),stdout=z)
  print('BUILT',m,flush=True)
 z=call(*args,'--run','Replay.lean','Counter90',*mods)
 log('kernel.log',z)
 ll=z.splitlines();assert ll[-1].startswith('PASS kernel replay: 6 modules,')
 assert [line.split()[1] for line in ll if line.startswith('BATCH ')]==mods
 info['kernel']=ll[-1];print(ll[-1],flush=True)
 ck=call('--fresh','--verbose','Counter90',tool=exe.parent/'leanchecker.exe')
 assert 'replaying Counter90 with --fresh' in ck
 log('checker.log',ck)
 s=(w/'Counter90.lean').read_text('utf8')
 ns=['Wedge.Control.'+n for n in re.findall(r'^theorem (\w+)',s,re.M)]
 defs=['Wedge.Control.'+n for n in re.findall(r'^def (\w+)',s,re.M)]
 query='import Counter90\n'+''.join('#print '+n+'\n'for n in defs)+''.join('#check '+n+'\n#print axioms '+n+'\n'for n in ns)
 (w/'Types.lean').write_text(query,encoding='utf8')
 text=call(*args,'Types.lean')
 ids=re.findall(r"'(Wedge\.[^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",text)
 assert len(ns)==5 and [x[0]for x in ids]==ns and all(set(ax.split(', '))<={'propext','Classical.choice','Quot.sound',''}for _,ax in ids)
 (w/'statements.txt').write_text(text,encoding='utf8',newline='\n')
 info.update(named=ns,statements=sha(w/'statements.txt'),end=stamp());save(w/'receipt.json',info)
 print('PASS Control',len(ns),info['statements'],flush=True)
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Do not use -O')
 verify(Path(sys.argv[1]))

