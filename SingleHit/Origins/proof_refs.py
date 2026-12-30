"""Extract theorem proof-value references, including caller-owned auxiliaries, from a checked build."""
import sys,os,subprocess as sp,json
from pathlib import Path
from verify import sha,r,exe,read,save
w=Path(sys.argv[1]).resolve()
assert __debug__
receipt=read(w/'receipt.json')
assert sha(exe)==receipt['lean']
objects=[m+'.olean' for m,x in receipt['modules'].items()if sha(w/(m+'.olean'))==x['obj']]
assert len(objects)==227
readback=r/'Evidence/BodyRefs.lean'
env=dict(os.environ,LEAN_PATH=str(w),LEAN_NUM_THREADS='1')
for k in ('LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTIONS','LEAN_OPTS'):env.pop(k,None)
z=sp.run([exe,'-j1','-M3500','-DElab.async=false','--run',readback,*objects],cwd=w,env=env,capture_output=True,encoding='utf8')
if z.returncode:raise RuntimeError((z.returncode,z.stdout[:800],z.stderr[:800]))
graph={};own={}
for l in z.stdout.splitlines():
 f,(n,refs)=json.loads(l)
 graph[n]=sorted(set(refs))
 own[n]=f
def find(start,end):
 q=[[start]];done={start}
 for path in q:
  for n in graph.get(path[-1],[]):
   if n==end:return [*path,n]
   if n in graph and n not in done:q.append([*path,n]);done.add(n)
 return []
res=[]
for start,ends in {'Circuit.withPhases':['Residue.allocate','Circuit.margins','Strands.commonSlope','Circuit.decomposition','Param.twoFamilies','Tiling.mass'],
 'Residue.order':['Residue.follow','Residue.occupations','Single.Only.noColumn'],
 'Ripple.givenFamily':['Ripple.rows','Ripple.seedRed','Ripple.onlyRise','middleCopy'],
 'Ripple.scaled':['Circuit.exactScale'],'Residue.allInputs':['Circuit.withPhases','Residue.order','branchCoverage']}.items():
 for end in ends:
  p=find('Wedge.'+start,'Wedge.'+end)
  res.append(dict(start=start,end=end,path=p,modules=[own.get(i)for i in p]))
  print(start,end,len(p))
out=dict(script=sha(Path(__file__)),reader=sha(readback),returncode=z.returncode,paths=res)
assert all(any(x['end']==t and x['path']for x in res)for t in ['Residue.allocate','Ripple.rows','Circuit.exactScale','Residue.order'])
if '--save'in sys.argv:save(r/'Evidence/paths.json',out)
else:assert read(r/'Evidence/paths.json')==out

