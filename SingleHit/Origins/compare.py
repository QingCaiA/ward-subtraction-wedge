"""Independent test of the new filters for every surviving parent ratio.
Uses parent routines for the old reference columns, including parent window predicates.
New prefix via direct per-heap NOR, new allocations by enumerating per-residue menus."""
from pathlib import Path
from math import gcd
from collections import Counter
import csv,sys,hashlib,json
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'Baseline'))
import circuit as old
def data(m,o):
 a,b,c=m;n=o.k*o.H
 buf=bytearray(c+n+b+c)
 for i in range(c,len(buf)):
  buf[i]=1-(buf[i-a]|buf[i-b]|buf[i-c])
 u=buf[n+c:]
 result=[]
 for w in (c,b,a):
  S=a+b+c-w;D=gcd(S,w)
  scores=[0]*D
  for t in range(S):
   if u[t] and (t>=w or not u[t+S-w]):scores[t%D]+=1
  result.append((w,S,D,scores))
 return result
def allowed(p,axis,target,hit):
 w,S,D,x=axis;g=gcd(p,D)
 if target%(D//g):return False
 target//=D//g
 stride=1
 if hit:
  step=p
  while step%D:step+=p
  assert S%step==0
  stride=S//step
 if target%stride:return False
 a=0
 for i in range(g):
  size=max(x[i::g])
  while size%stride:size+=1
  if hit and 2*size*D>S:return False
  a+=size
 return target>=a and (not hit or target<=g*(S//D//2//stride*stride))
def check(m,tag,o,I,rs):
 a,b,c=m;g=gcd(*m)
 u,v,w,B=old.parameters(o,tag);S=u+v;E=u+w;F=v+w
 rows=data(m,o);assert [sum(r[3])for r in rows]==list(I)
 x,y,z=[next(r for r in rows if r[1]==s)for s in (S,E,F)]
 out=[list(rs),[],[],[],[]]
 for j in rs:
  p=S//j;top=0
  for V in range((p-2)//2+1):
   if V*j<sum(x[3]):continue
   for R in range(1,min(p-2*V,1+(E*V-sum(y[3])*p)//v)):
    T=p-2*V-R
    if (E*V-v*R)%p or (F*V-u*T)%p:continue
    Y=(E*V-v*R)//p;Z=(F*V-u*T)//p
    X=j*V;X0=X-sum(x[3]);Y0=Y-sum(y[3]);Z0=Z-sum(z[3])
    if 2*max(X0,Y0,Z0)>X0+Y0+Z0 or min(X0,Y0,Z0)<0:continue
    K=(R*F+T*E)//p;C=gcd(K,R,T)
    if j*C>B or (a*b*c%2 and C%2):continue
    if not old.margin(m,tag,p,(V,R,T),j*C) or not old.integer_ok(a,E,F,p,j,g,R,T):continue
    if not allowed(p,x,X,True):continue
    top=max(1,top)
    if not allowed(p,y,Y,False)or not allowed(p,z,Z,False):continue
    top=max(2,top)
    if not (2*w%p and 3*w%p):continue
    top=max(3,top)
    W=(c-b)//g
    if b-2*a==4*g and W>=17 and (W-5)%6==0 and o.r==6*g:continue
    top=4;break
   if top==4:break
  for i in range(1,top+1):out[i].append(j)
 return out
def main():
 parent=json.loads((root/'Evidence/phase.json').read_bytes());result={}
 for name in ('old','new','stress'):
  f=root/'Baseline/reference'/(name+'.csv')
  hh=hashlib.sha256();ct=0
  with f.open(encoding='utf-8-sig')as fh:
   reader=csv.reader(fh);next(reader)
   for row in reader:
    tag=row[5];primes=row[-1]
    if len(tag)!=1 or int(row[9]) or not primes:continue
    m=tuple(map(int,row[:3]));o=old.Ring(*m);I=old.initial(m,o.k*o.H)
    rs=old.run(o,tag,I,list(map(int,primes.split())))[0][-1]
    if not rs:continue
    cuts=check(m,tag,o,I,rs)
    ct+=1;hh.update((json.dumps([m,tag,cuts],separators=(',',':'))+'\n').encode())
  print(name,ct,hh.hexdigest(),flush=True)
  assert hh.hexdigest()==parent['files'][name]['new'] and ct==parent['files'][name]['screened']
  result[name]=dict(n=ct,digest=hh.hexdigest())
 print('PASS',sum(z['n']for z in result.values()))
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Do not use -O')
 main()

