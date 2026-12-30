"""Integer necessary conditions for R41. Candidate status is conditional on the branch.
The exact column checks the proposed least modulus, the prime columns allow any divisor of that modulus."""
from pathlib import Path
from math import gcd
import csv, argparse, sys, hashlib, json
from solve import Ring,prime_parts
from prefix_cost import initial
from joint import cases,margin
root=Path(__file__).resolve().parent
def parameters(o,tag):
 a,b,c=o.moves
 u,v,w={'A':(a,b,c),'H':(a,c,b),'B':(b,c,a)}[tag]
 W,r,x=o.W,o.r,o.x
 P=(W-r+min(r-x,2*max(0,r-2*x)))//2 if tag=='H' else min(x,r-x,W-r,W-2*x)
 return u,v,w,P
def integer_ok(a,E,F,d,m,g,r,t):
 # For the least modulus only. For multiples of the reduced denominator,
 # the four compulsory crossings are at h-1, h (both ways), and h+1.
 b=gcd(r,t)
 step=(t//b)*E+(r//b)*F
 for i in range(1,b):
  L=i*step%d
  if not L:continue
  if min(L,d-L)<min(a,2*m):return False
  for z in [L+E-F,L+F-E]:
   if min(z%d,(-z)%d)<m*g:return False
 return True
def level(o,tag,j,score):
 a,b,c=o.moves;u,v,w,P=parameters(o,tag)
 E=u+w;F=v+w;d=(u+v)//j
 assert j>1 and j*d==u+v
 best=0;ex=None
 for row in cases(o.moves,tag,d,score):
  z,r,t,X,Y,Z=row
  if not margin(o.moves,tag,d,row,j*o.g):continue
  K,rem=divmod(t*E+r*F,d);assert not rem
  C=gcd(r,t,K)
  assert X+Y-Z==u-j*r and X+Z-Y==v-j*t and Y+Z-X==w-K
  new=1
  if (a*b*c%2==0 or C%2==0) and C*j<=P:
   new=2
   if margin(o.moves,tag,d,row,j*C):
    new=3
    if integer_ok(a,E,F,d,j,o.g,r,t):
     new=4
  if new>best:
   ex=dict(z=z,r=r,t=t,K=K,C=C,limits=[j*C,P],prefix_target=[X,Y,Z])
   best=new
   if best==4:break
 return best,ex
def run(o,tag,score,primes):
 u,v,w,P=parameters(o,tag);S=u+v;W=o.W;x=o.x;r=o.r;g=o.g
 h,s=divmod(W,r)
 if (h>=2 and s<=x and 2*x+s<=r) or not o.conflict:return [[],[],[],[],[]],{}
 levels=[[],[],[],[],[]];ex={}
 for j in primes:
  if j*g>P:continue
  val,info=level(o,tag,j,score)
  if val:ex[str(j)]=[val,info]
  for i in range(min(3,val)):levels[i].append(j)
 if levels[2]:
  for m in range(2,P//g+1):
   if S%(m*g) or not all(p in levels[2] for p in prime_parts(m)):continue
   if str(m) in ex:val=ex[str(m)][0]
   else:
    val,info=level(o,tag,m,score)
    if val:ex[str(m)]=[val,info]
   if val==4:
    levels[3].append(m)
    if tag=='B' and m%2==0 and S%4==2 and (3*W+2*x)*(W+x)<S:continue
    if x==3*g and W%(2*g)==0 and W>=8*g and r==W-2*g:continue
    levels[4].append(m)
 return levels,ex
def checks(m,factor=1):
 o=Ring(*m);n=factor*o.k*o.H;score=initial(m,n)
 data=dict(moves=m,x=o.x,W=o.W,k=o.k,r=o.r,g=o.g,n=n,ledger=score,branches={})
 for tag in 'AHB':
  primes=[p['prime'] for p in o.screen(tag)]
  L,ex=run(o,tag,score,primes)
  data['branches'][tag]=dict(parent_primes=primes,joint=L[0],budget=L[1],cycle=L[2],possible_ratios=L[3],final=L[4],
   witnesses=ex,no_even=all(m%2 for m in L[4]),full_if_only=not L[4])
 data['hit_gcd']=all(x['full_if_only'] for x in data['branches'].values())
 data['warning']='每支以恰单命中该和为前提。候选非空只表示未排除。前三列按素因子，后两列按假定的实际缩短倍数。'
 return data
def measure(parent):
 ans={};examples={};ct=0;single=0
 for name in ['old','new','stress']:
  path=parent/(name+'.csv')
  stats={tag:[[0,0] for _ in range(5)] for tag in 'AHB'}
  state=hashlib.sha256()
  with path.open(encoding='utf-8-sig') as f:
   lines=csv.reader(f);next(lines)
   for row in lines:
    ct+=1
    a,b,c,p,q,tag,L,plus,minus,triples,tR,tT,five,widths,gaps,primes=row
    single+=int(len(tag)==1)
    if len(tag)!=1 or int(triples) or not primes:continue
    m=tuple(map(int,row[:3]));o=Ring(*m)
    vals=initial(m,o.k*o.H)
    cols,ex=run(o,tag,vals,list(map(int,primes.split())))
    state.update((json.dumps(cols,separators=(',',':'))+'\n').encode())
    for i,v in enumerate(cols):
     stats[tag][i][0]+=int(bool(v));stats[tag][i][1]+=int(any(j%2==0 for j in v))
     if i and not v and cols[i-1] and tag+str(i) not in examples:
      examples[tag+str(i)]=dict(m=m,old=cols[i-1],stage=i,witness=ex)
  ans[name]=dict(hash=hashlib.sha256(path.read_bytes()).hexdigest(),decisions=state.hexdigest(),stats=stats)
  print(name,stats,flush=True)
 result=dict(rows=ct,singles=single,reference=ans,examples=examples,
  totals={tag:[[sum(i['stats'][tag][k][j] for i in ans.values()) for j in range(2)] for k in range(5)] for tag in 'AHB'})
 assert [result['totals'][tag][0] for tag in 'AHB']==[[10774,6813],[21264,13999],[7937,5454]]
 print(result['totals'])
 return result
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Use Python without -O')
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('moves',nargs='*',type=int);p.add_argument('--factor',type=int,default=1)
 p.add_argument('--reference',type=Path);p.add_argument('--save',type=Path)
 args=p.parse_args()
 if args.reference:r=measure(args.reference)
 else:
  if len(args.moves)!=3 or args.factor<0:p.error('supply a b c and a nonnegative --factor')
  r=checks(tuple(args.moves),args.factor)
  print(json.dumps(r,ensure_ascii=False,indent=2))
 if args.save:args.save.write_text(json.dumps(r,ensure_ascii=False,indent=1),encoding='utf8')
 elif args.reference:assert r==json.loads((root/'benchmark.json').read_bytes()) or json.loads(json.dumps(r))==json.loads((root/'benchmark.json').read_bytes())
