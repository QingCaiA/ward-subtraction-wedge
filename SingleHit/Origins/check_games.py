"""Independent ordinary mex, phase counts, and forward tip traces. No inference from a bounded failed search."""
from pathlib import Path
import sys,json,hashlib,math,collections
R=Path(__file__).resolve().parent
def digest(s):return hashlib.sha256(s).hexdigest()
def word(m,guess=0):
 a,b,c=m;H=a+c
 G=bytearray()
 n=0;size=max(guess,8*H)+b+2*c
 while True:
  while n<size:
   seen=(1<<G[n-a] if n>=a else 0)|(1<<G[n-b] if n>=b else 0)|(1<<G[n-c] if n>=c else 0)
   G.append((~seen&-~seen).bit_length()-1)
   n+=1
  P=bytes(int(x==0) for x in G)
  def period(L):
   for d in (H,a+b,b+c):
    if L[-c:]!=L[-c-d:-d]:continue
    block=L[-d:]
    p=(block+block).find(block,1)
    assert p>0 and d%p==0
    q=next((i+1 for i in range(n-p-1,-1,-1)if L[i]!=L[i+p]),0)
    assert q+p+c<=n
    return p,q
  p=period(P);s=period(G)
  if p and s:
   assert p[0]==s[0]
   return p[0],p[1],s[1],P,G
  if size>5000000:raise ValueError(m)
  size*=2
def sources(m,p,q,P):
 a,b,c=m;W=c-b;x=b-2*a;H=a+c;k,r=divmod(b-a,W);base=k*H
 def o(n):return P[n if n<q else q+(n-q)%p]
 def traces(d,e):
  # The first and second alternatives are the actual H / (d+b) steps of MarkRoad.
  def link(n):return o(n) and o(n+e+b-d)
  def tip(n):return link(n) and not link(n+d+b)
  L=[i for i in range(W) if (i>=x and (i<r-x or i>=r) if d==c else i<r-2*x or (i>=r and i-r<W-2*x))]
  tips=[t for t in range(H) if tip((q//H+1)*H+t)]
  out=[]
  for seed in L:
   s=base+seed
   if not link(s):continue
   seen={s:None};queue=[s]
   for i in queue:
    if i>=q and tip(i):
     path=[i]
     while seen[path[-1]] is not None:path.append(seen[path[-1]])
     path.reverse()
     assert path[0]==base+seed and all(link(t) for t in path)
     out.append(dict(seed=seed,phase=i%H,path=path,steps=[b-a for a,b in zip(path,path[1:])]))
     break
    opts=[t for t in [i+H,i+d+b] if link(t)]
    if not opts and link(i+2*d):opts=[i+2*d]
    for y in opts:
     # Cap exploratory trace enumeration. Only positive paths are reported.
     if y>q+12*H:continue
     if y not in seen:seen[y]=i;queue.append(y)
  return dict(tips=tips,paths=out)
 return dict(right=traces(c,a),left=traces(a,c))
def study(m,guess=0,trace=False):
 a,b,c=m;W=c-b;x=b-2*a;k,r=divmod(b-a,W);H=a+c
 p,q,Q,O,G=word(m,guess)
 tag=''.join(t for t,s in zip('AHB',(a+b,a+c,b+c))if not s%p)
 data=dict(m=m,k=k,x=x,W=W,r=r,p=p,q=q,Q=Q,tag=tag,sha256_G=digest(G[:Q+p]),sha256_O=digest(O[:q+p]))
 if len(tag)!=1:return data
 u,v,w={'A':(a,b,c),'H':(a,c,b),'B':(b,c,a)}[tag]
 E,F,S=u+w,v+w,u+v
 def o(i):return O[q+(i-q)%p]
 red=[i for i in range(S) if o(i) and not o(i+E)]
 blue=[i for i in range(S) if o(i+u) and not o(i+w)]
 mr,mt=len(red),len(blue)
 Z=sum(o(i)for i in range(S))
 K,b0=divmod(mt*E+mr*F,S);assert b0==0 and 2*Z+mr+mt==S
 rr,tt=set(red),set(blue)
 nxt={}
 for i in rr|tt:
  y=(i+F)%S;z=(i+E)%S
  assert (y in rr) != (z in tt)
  nxt[i]=y if y in rr else z
 assert set(nxt)==set(nxt.values())
 cs=[]
 while nxt:
  i=st=min(nxt);L=[]
  while i in nxt:L.append(i);i=nxt.pop(i)
  assert i==st and len(L)*mr==sum(i in rr for i in L)*(mr+mt)
  cs.append(L)
 assert len(cs)==math.gcd(mr,mt,K)
 data.update(Z=Z,R=mr,T=mt,K=K,C=len(cs),pair=[i for i in red if (i+3)%S in rr],
    first=[i for i in red if i<W],middle=[i for i in red if 3*(i-4)>=S and 2*(i-7)<=S])
 if trace:
  data.update(red=red,blue=blue,cycles=cs)
  if tag=='H':data['tipEvidence']=sources(m,p,q,O)
 return data
def main():
 controls=[study(m,trace=True)for m in [(53,110,127),(75,153,169),(64,136,163),(89,180,191),(30,62,69),(60,127,153),(72,156,190)]]
 assert [(v['p'],v['q'],v['Q'])for v in controls[:3]]==[(180,2696,2749),(244,3500,3650),(227,3474,3538)]
 assert controls[2]['red']==[76,148,220]
 assert controls[0]['tipEvidence']['right']['tips']==[7,175]
 rows=[]
 for h in range(2,11):
  for k in range(2,13):
   W=6*h+5;a=k*W+2;b=2*a+4;c=b+W;H=a+c
   q=((h+1)*k+6)*H-(W-13)
   v=study((a,b,c),q+H)
   assert (v['p'],v['q'],v['tag'],v['middle'])==(H,q,'H',[a+W]) and 4 in v['pair']
   rows.append(v)
 data=dict(controls=controls,family=rows)
 s=json.dumps(data,indent=1,ensure_ascii=False)
 path=R/'Evidence/games.json'
 if '--save' in sys.argv:path.write_text(s,encoding='utf8',newline='\n')
 else:assert s==path.read_text('utf8')
 print('PASS',len(rows),digest(s.encode()))
 for t in controls:print(t['m'],t['p'],t['q'],t['Q'],t['tag'],t.get('C'))
 print(controls[0]['tipEvidence'])
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Do not use -O')
 main()

