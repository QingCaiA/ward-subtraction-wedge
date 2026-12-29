"""Joint necessary test at a finite prefix. It never reports a witness of shortening."""
from solve import Ring,frequency
from prefix_cost import initial,counts,fits
from pathlib import Path
import sys,csv,json,hashlib,argparse
from math import gcd
def cases(m,tag,d,scores):
 a,b,c=m;A,H,B=scores
 u,v,w,s,e,f={'A':(a,b,c,A,H,B),'H':(a,c,b,H,A,B),'B':(b,c,a,B,A,H)}[tag]
 assert (u+v)%d==0
 j=(u+v)//d
 for z in range(max(0,-(-s//j)),(d-2)//2+1):
  X=z*j
  for r,Y in counts(u+w,v,d,z,e):
   t=d-2*z-r
   if t<1:continue
   Z,h=divmod((v+w)*z-u*t,d)
   if not h and abs((Y-e)-(Z-f))<=X-s<=Y-e+Z-f:yield z,r,t,X,Y,Z
def margin(m,tag,d,row,g):
 a,b,c=m;E,F={'A':(a+c,b+c),'H':(a+b,b+c),'B':(a+b,a+c)}[tag]
 z,r,t=row[:3]
 for n in range(1,r+t):
  h,i=divmod(n*r,r+t)
  if i and any(not g<=(n*E+y*(F-E))%d<=d-g for y in (h,h+1)):return False
 return True
def joint(o,tag,j,scale=1):
 m=o.moves
 d=dict(A=o.A,H=o.H,B=o.B)[tag]//j
 I=initial(m,scale*o.k*o.H)
 return next((r for r in cases(m,tag,d,I) if margin(m,tag,d,r,j*o.g)),None)
def check(m,scale=1):
 o=Ring(*m)
 out={}
 for tag in 'AHB':
  rows=[]
  for w in o.screen(tag):
   j=w['prime'];z=joint(o,tag,j,scale)
   rows.append(dict(j=j,d=w['shift'],linked=z))
  out[tag]=rows
 return dict(moves=m,n=scale*o.k*o.H,window=initial(m,scale*o.k*o.H),tested=out,
    warning='候选通过只表示未被排除。分支是条件输入。空列表可能来自父项已解决分区。')
def bench(parent):
 stats={};ex={}
 for name in ['old','new','stress']:
  f=parent/(name+'.csv')
  a0={t:[[0,0] for i in range(5)] for t in 'AHB'}
  with f.open(encoding='utf-8-sig') as file:
   rows=csv.reader(file);next(rows)
   for a,b,c,p,q,tag,L,plus,minus,triples,tR,tT,five,widths,gaps,primes in rows:
    if len(tag)!=1 or int(triples) or not primes:continue
    m=a,b,c=int(a),int(b),int(c)
    o=Ring(*m);k,H,x,W,r,g=o.k,o.H,o.x,o.W,o.r,o.g
    h,s=divmod(W,r)
    if h>=2 and s<=x and 2*x+s<=r or not o.conflict:continue
    S,E,F={'A':(a+b,a+c,b+c),'H':(a+c,a+b,b+c),'B':(b+c,a+b,a+c)}[tag]
    assert S==int(p)
    I=initial(m,k*H)
    orig=[j for j in map(int,primes.split()) if (tag!='H' or 2*j*g<=W-r+min(r-x,2*max(0,r-2*x))) and frequency(E,F,S//j,j*g)]
    before=[j for j in orig if fits(m,tag,S//j,I)]
    if not before:continue
    tiled=[j for j in before if next(cases(m,tag,S//j,I),None)]
    linked=[j for j in tiled if joint(o,tag,j)]
    for stage,data in enumerate([before,tiled,linked,[j for j in linked if joint(o,tag,j,2)],[j for j in linked if joint(o,tag,j,4)]]):
     a0[tag][stage][0]+=int(bool(data));a0[tag][stage][1]+=int(2 in data)
    for label,left,right in [('tile',before,tiled),('link',tiled,linked)]:
     if 2 in left and 2 not in right and (tag+label) not in ex:
      ex[tag+label]=dict(m=m,n=k*H,I=I,old=fits(m,tag,S//2,I),tiled=list(cases(m,tag,S//2,I)),state=check(m))
  stats[name]=dict(hash=hashlib.sha256(f.read_bytes()).hexdigest(),counts=a0)
  print(name,a0,flush=True)
 return dict(reference=stats,total={t:[[sum(z['counts'][t][s][i] for z in stats.values()) for i in range(2)] for s in range(5)] for t in 'AHB'},examples=ex)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('moves',nargs='*',type=int)
 p.add_argument('--factor',type=int,default=1);p.add_argument('--reference',type=Path);p.add_argument('--save',type=Path)
 a=p.parse_args()
 if a.factor<0:raise ValueError('factor')
 z=bench(a.reference) if a.reference else check(tuple(a.moves),a.factor)
 if a.save:a.save.write_text(json.dumps(z,ensure_ascii=False,indent=1),encoding='utf8')
 print(json.dumps(z.get('total',z),ensure_ascii=False))
