"""Independent check of the 90-cycle. This word is deliberately NOT the ordinary game."""
from pathlib import Path
from math import gcd
import re,json,sys,hashlib
r=Path(__file__).resolve().parent
m=(53,110,127)
word='001120001120011120011200111200111200112001112001110001120011100011200011200112000112000112'
def mex(xs):return next(i for i in range(4)if i not in xs)
def main():
 assert __debug__
 G=[]
 for i in range(777):G.append(mex({G[i-d] for d in m if i>=d}))
 assert len(word)==90
 cyc=list(map(int,word))
 pack=lambda w:sum(v<<(2*i) for i,v in enumerate(w))
 assert [pack(G),pack(cyc)]==[int(s,16)for s in re.findall(r'read (0x[0-9a-f]+)',(r/'Control/Counter90.lean').read_text('utf8'))]
 assert cyc[2]!=G[2]
 O=lambda i:cyc[i%90]==0
 assert all(cyc[i]==mex({cyc[(i-j)%90]for j in m}) and O(i)==(not any(O(i+j)for j in m))for i in range(90))
 assert all(any(O(i)!=O(i+j)for i in range(90))for j in range(1,90))
 R={i for i in range(90)if O(i)and not O(i+163)}
 T={i for i in range(90)if O(i+53)and not O(i+110)}
 assert len(R)==2 and len(T)==12 and sum(map(O,range(90)))==38
 i=50;walk=[]
 while i not in walk:
  walk.append(i)
  a=(i+163)%90;b=(i+237)%90
  assert (a in T)!=(b in R)
  i=a if a in T else b
 assert i==50 and set(walk)==R|T
 X=lambda i:G[i]==0
 def score(f,n,s,w,d):
  return [sum(f(t)for t in range(n+i,n+s,d))-sum(f(t)and f(t+s-w)for t in range(n+i,n+w,d))for i in range(d)]
 modes={}
 for n in range(541):
  tot=[]
  for S,w in [(163,127),(180,110),(237,53)]:
   for d in range(1,gcd(S,w)+1):
    if S%d or w%d:continue
    u,v=score(X,n,S,w,d),score(O,n,S,w,d)
    assert all(i<=j for i,j in zip(u,v))
    if n==540:modes[f'{S}/{d}']=[u,v]
    if d==1:tot.append(sum(v)-sum(u))
  assert 2*max(tot)<=sum(tot)
 assert all(any(O(i+k*110)for k in range(9))for i in range(90))
 assert any(O(i)and O(i+220)for i in range(90)) and any(O(i)and not O(i+220)for i in range(90))
 assert {4,7}.isdisjoint(R)
 out=dict(m=m,word=word,red=sorted(R),blue=sorted(T),cycle=walk,K=(12*163+2*237)//90,moduli=modes,
    first_mismatch=next(i for i in range(90)if G[i]!=cyc[i]),prefix_starts_checked=541)
 s=json.dumps(out,ensure_ascii=False,indent=1)
 f=r/'Evidence/counter90.json'
 if '--save'in sys.argv:f.write_text(s,encoding='utf8',newline='\n')
 else:assert f.read_text('utf8')==s
 print('PASS',hashlib.sha256(s.encode()).hexdigest(),walk)
if __name__=='__main__':main()

