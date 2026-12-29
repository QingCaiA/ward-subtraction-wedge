"""Independent inventory of project symbols, duplicate slots, root statements and parent comparison."""
import json, re, hashlib, collections, os, subprocess, sys, gzip
from pathlib import Path
r=Path(__file__).resolve().parent
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def main():
 w=Path(sys.argv[1]).resolve()
 mods=json.loads((r/'modules.json').read_bytes());parent=json.loads((r/'support/parent.json').read_bytes())['modules']
 ns=mods[len(parent):];assert len(mods)==213 and len(ns)==22
 names=[]
 for m in ns:
  a=(r/'Lean'/(m+'.lean')).read_text('utf8')
  assert re.findall(r'^namespace (\S+)',a,re.M)==['Wedge.Circuit']
  names.extend('Wedge.Circuit.'+n for n in re.findall(r'^theorem (\S+)',a,re.M))
 assert len(set(names))==len(names)
 exe=Path(os.environ['R41_LEAN'])
 env=dict(os.environ,LEAN_PATH=str(w),LEAN_NUM_THREADS='1');env['PATH']=str(exe.parent)+os.pathsep+env['PATH']
 for k in ('LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTIONS','LEAN_OPTS','LEAN_ABORT_ON_PANIC'):env.pop(k,None)
 parts=['Wedge.region','Wedge.Exact','Wedge.loss','Wedge.Road.Once','Wedge.Circuit.Trail','Wedge.Circuit.Fleet','Wedge.Circuit.Census','Wedge.Circuit.Turns','Wedge.Circuit.Consistent','Wedge.Circuit.LeastOption']
 query='import CycleMain\n'+''.join('#print '+n+'\n' for n in parts)+''.join('#check '+n+'\n#print axioms '+n+'\n' for n in names)
 (w/'ReadBack.lean').write_text(query,encoding='utf8',newline='\n')
 p=subprocess.run([exe,'-j1','-DwarningAsError=true','-DElab.async=false','ReadBack.lean'],env=env,cwd=w,encoding='utf8',capture_output=True)
 if p.returncode or p.stderr:raise RuntimeError((p.returncode,p.stdout[:800],p.stderr[:900]))
 ids=re.findall(r"'(Wedge\.Circuit\.[^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",p.stdout)
 assert [i[0] for i in ids]==names
 assert all(set(ax.split(', '))<={'propext','Classical.choice','Quot.sound',''} for _,ax in ids)
 if '--save' in sys.argv:
  (r/'statements.txt').write_text(p.stdout,encoding='utf8',newline='\n')
 else:assert (r/'statements.txt').read_text('utf8')==p.stdout
 print('Declarations and axioms',len(names),flush=True)
 if '--types' in sys.argv:return
 cert=json.loads((r/'receipt.json').read_bytes())
 log=(w/'kernel.log').read_bytes();lines=log.decode().splitlines()
 batch=[l.split()[1] for l in lines if l.startswith('BATCH ')];assert batch==mods
 slot=collections.Counter(l.split()[-1] for l in lines if l.startswith('SLOT '))
 copied=collections.Counter(l.split()[-1] for l in lines if l.startswith('RECHECK '))
 unique=[l[7:] for l in lines if l.startswith('REPLAY ')]
 assert collections.Counter(unique)+copied==slot and len(unique)==len(set(unique))==len(slot)
 assert all(x in slot for x in names)
 assert all(sha(w/(i+'.lean'))==sha(r/('Lean' if i in ns else 'support')/(i+'.lean')) for i in mods)
 assert all(sha(r/'support'/(i+'.lean'))==h for i,h in parent.items())
 assert (r/'public-driver.sha256').read_text().strip()==sha(r/'verify.py')
 assert all(sha(w/(i+'.lean'))==v['src'] for i,v in cert['modules'].items())
 assert all(sha(w/(i+'.olean'))==v['obj'] for i,v in cert['modules'].items() if i in mods) if '--save' in sys.argv else True
 assert 'replaying CycleMain with --fresh' in (w/'checker.log').read_text('utf8')
 extra=dict(modules=len(batch),added=ns,named=len(names),entries=sum(slot.values()),unique=len(unique),copies=sum(copied.values()),duplicate_names=sorted(copied),
            source_checks=True,statement_sha256=sha(r/'statements.txt'),allowed=['propext','Classical.choice','Quot.sound'])
 if '--save' in sys.argv:
  assert hashlib.sha256(log).hexdigest()==cert['modules']['Replay']['raw_log_sha256']
  (r/'kernel.log.gz').write_bytes(gzip.compress(log,mtime=0))
  (r/'inventory.json').write_text(json.dumps(extra,ensure_ascii=False,indent=1),encoding='utf8')
 else:assert extra==json.loads((r/'inventory.json').read_bytes())
 print('PASS readback',len(unique),sum(copied.values()))
if __name__=='__main__':
 if not __debug__:raise ValueError('Use Python without -O')
 main()
