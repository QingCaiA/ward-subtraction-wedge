"""Read back and cross-compare two receipts. With --collect used by the author, copy the evidence."""
import re,os,json,hashlib,sys,gzip,shutil,collections
from pathlib import Path
root=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(p.read_bytes())
def check(w,control,collect):
 name=w.name;dest=root/'Evidence'/name
 if collect:
  dest.mkdir(exist_ok=True)
  files=['receipt.json','statements.txt','kernel.log.gz','checker.log.gz']
  if not control:files+=['parent.json']
  for f in files:shutil.copyfile(w/f,dest/f)
  for log in ([name+'.log'] if control else [name+'-parent.log',name+'-finish.log']):
   shutil.copyfile(w.parent/log,dest/log)
 p=load(dest/'receipt.json')
 assert p['script']==sha(root/('check_control.py' if control else 'verify.py'))
 assert p['statements']==sha(dest/'statements.txt')
 assert p['kernel.log']==sha(dest/'kernel.log.gz')
 assert p['checker.log']==sha(dest/'checker.log.gz')
 args=p['calls'];assert all(i[-2 if not control else -1]==0 for i in args)
 prev=load(root/'Baseline/receipt.json')
 assert p['version']==prev['version'] and p['lock'].endswith(sha(root/'support/distribution.sha256'))
 if control:
  assert p['base_script']==sha(root/'verify.py')
  files=['Data','Rows','Game','Windows','Flux','Counter90'];new=['Counter90']
 else:
  assert p['replay_source']==sha(root/'support/Replay.lean')
  assert p['toolchain']==sha(root/'support/toolchain.py')
  pref=load(dest/'parent.json')
  assert all(p['modules'][i]==x for i,x in pref['modules'].items())
  assert list(pref['modules'])==load(root/'Baseline/modules.json')
  new=load(root/'added.json')
  files=list(pref['modules'])+new
 assert len(files)==len(set(files)) and files[-1]==('Counter90' if control else 'OriginMain')
 assert gzip.decompress((dest/'checker.log.gz').read_bytes()).decode().find('replaying '+files[-1]+' with --fresh')>=0
 ns=[]
 for m,data in p['modules'].items():
  f=root/('Control' if control and m in ('Counter90','Replay') else 'Lean' if m in new else 'support')/(m+'.lean')
  assert sha(f)==data['src'],m
  if m in files and m not in new:assert prev['modules'][m]['src']==data['src']
  if m in new:
   sections=[]
   for line in f.read_text('utf8').splitlines():
    if line.startswith('namespace '):sections.append(line.split()[1])
    if line.startswith('end '):assert sections.pop()==line.split()[1]
    if line.startswith('theorem '):ns.append('.'.join([*sections,line.split()[1]]))
  if collect and 'obj' in data: assert sha(w/(m+'.olean'))==data['obj']
 assert ns==p['named']
 text=(dest/'statements.txt').read_text('utf8')
 ids=re.findall(r"'(Wedge\.[^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",text)
 assert [a for a,b in ids]==ns and all(set(b.split(', '))<={'','propext','Classical.choice','Quot.sound'}for a,b in ids)
 lines=gzip.decompress((dest/'kernel.log.gz').read_bytes()).decode().splitlines()
 assert [l.split()[1] for l in lines if l.startswith('BATCH ')]==files
 assert lines[-1]==(p['kernel']if control else p['kernel']['passline'])
 slots=collections.Counter(l.split()[-1]for l in lines if l.startswith('SLOT '))
 checks=collections.Counter(l.split()[-1]for l in lines if l.startswith('RECHECK '))
 names=[l[7:]for l in lines if l.startswith('REPLAY ')]
 assert collections.Counter(names)+checks==slots and len(names)==len(set(names))==len(slots)
 assert all(n in slots for n in ns)
 return p
def main():
 if not __debug__:raise RuntimeError('Do not use -O')
 collect='--collect'in sys.argv
 summary=[]
 for base,control in [('clean',False),('negative',True)]:
  a,b=[check(root.parent/'work'/(base+str(i)),control,collect)for i in [1,2]]
  for k in ['script','statements','version','lock','kernel','named']:assert a[k]==b[k],k
  diff=[m for m in a['modules']if a['modules'][m].get('obj')!=b['modules'][m].get('obj')]
  summary.append(dict(base=base,kernel=a['kernel'],theorems=len(a['named']),objects_different=diff,
   same_kernel_log=a['kernel.log']==b['kernel.log'],calls=[len(a['calls']),len(b['calls'])],verified=True))
 print(json.dumps(summary,indent=1))
 path=root/'Evidence/audit.json'
 if collect:path.write_text(json.dumps(summary,indent=1),encoding='utf8',newline='\n')
 else:assert load(path)==summary
if __name__=='__main__':main()

