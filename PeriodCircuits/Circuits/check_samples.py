"""Recompute the held-out feature rows and examples by ordinary mex instead of NOR."""
import sys,json,itertools
from math import gcd
from collections import Counter
from pathlib import Path
from make_samples import play,turnData
from circuit import checks
root=Path(__file__).resolve().parent
def recalc(m):
 p,q,Q,O,G=play(m);u,v,w,R,T,K=turnData(m,p,O)
 assert p==u+v
 # Reverse direction, reading the step from the landing color.
 unseen=R|T;data=[];r=len(R);t=len(T)
 while unseen:
  i=max(unseen);n=i;N=red=distance=0
  while n in unseen:
   unseen.remove(n);N+=1;red+=n in R
   d=w+(v if n in R else u);n=(n-d)%p;distance+=d
  assert n==i and distance%p==0
  data.append([N,gcd(red,N-red,distance//p)])
 return [[len(data),gcd(r,t),gcd(r,t,K),c,1,l*len(data),r+t] for l,c in data]
def main():
 trial=json.loads((root/'discovery.json').read_bytes())
 result={}
 for label in ['train','hold']:
  checked=games=0
  for m,h in itertools.groupby(trial[label],key=lambda x:tuple(x['moves'])):
   orig=[v['values'] for v in h]
   assert sorted(recalc(m))==sorted(orig)
   games+=1;checked+=len(orig)
  result[label]=dict(games=games,rows=checked)
 for m in [(53,110,127),(65,133,143),(75,153,169),(64,136,163),(73,151,171),(84,177,213)]:
  p,q,Q,O,G=play(m)
  u,v,w,R,T,K=turnData(m,p,O)
  r,t=len(R),len(T);C=gcd(r,t,K)
  tag='AHB'[[m[0]+m[1],m[0]+m[2],m[1]+m[2]].index(p)]
  case=checks(m)
  s=case['branches'][tag]
  result[str(m)]=dict(p=p,q=q,Q=Q,only=tag,R=sorted(R),T=sorted(T),K=K,C=C,n=case['n'],
    ledger=case['ledger'],trial=s,next_window=checks(m,2)['branches'][tag]['final'])
 assert result['(53, 110, 127)']['trial']['final']==[2,3,4]
 assert result['(53, 110, 127)']['next_window']==[3]
 assert result['(75, 153, 169)']['trial']['joint']==[2]
 assert result['(75, 153, 169)']['trial']['cycle']==[]
 assert result['(64, 136, 163)']['R']==[76,148,220]
 path=root/'samples.json'
 if '--save' in sys.argv:path.write_text(json.dumps(result,indent=1),encoding='utf8')
 else:assert json.loads(path.read_bytes())==json.loads(json.dumps(result))
 print('PASS reverse walks and independent mex',result['train'],result['hold'])
if __name__=='__main__':
 if not __debug__:raise ValueError('Use Python without -O')
 main()
