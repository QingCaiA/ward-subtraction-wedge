"""Re-evaluate exactly the parent candidates. No true period is used to filter a branch."""
from pathlib import Path
import sys,csv,math,json,hashlib,collections
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'Baseline'))
from circuit import Ring,parameters,initial,cases,margin,integer_ok,run,checks
from math import gcd
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def bits(m,n):
 a,b,c=m;hist=0;W=0;mask=(1<<a)-1
 for j in range(0,n+b+c,a):
  x=~(hist|(hist>>(c-a))|(hist>>(c-b)))&mask
  hist=(hist>>a)|(x<<(c-a))
  if j+a>n:W |= x<<(j-n) if j>=n else x>>(n-j)
 return W
def stripe(W,S,w):
 d=gcd(S,w)
 Y=W&(W>>(S-w))&((1<<w)-1)
 U=W&((1<<S)-1)&~Y
 M=((1<<S)-1)//((1<<d)-1)
 return [((U>>i)&M).bit_count()for i in range(d)]
def lower(x,p,hit=False,S=0):
 # With g=gcd(d,p), V_i has period g. On the hit axis b=p/g, c=(S/d)/b.
 d=len(x);g=gcd(d,p);h=d//g
 c=S//p//h if hit else 1
 if hit:assert c*(p//g)*d==S
 a=[(max(x[i::g])+c-1)//c*c for i in range(g)]
 return h*sum(a),h,(hit and 2*max(a)*d>S)
def family(m):
 a,b,c=m;g=gcd(*m);a//=g;b//=g;c//=g
 W=c-b
 return b==2*a+4 and W>=17 and W%6==5 and (a-2)%W==0 and (a-2)//W>=2
def advance(o,tag,ratios,I):
 a,b,c=o.moves;u,v,w,P=parameters(o,tag);S,E,F=u+v,u+w,v+w
 W=bits(o.moves,o.k*o.H)
 X,Y,Z=stripe(W,S,w),stripe(W,E,v),stripe(W,F,u)
 assert (sum(X),sum(Y),sum(Z))==tuple(I['AHB'.index(t)] for t in {'A':'AHB','H':'HAB','B':'BAH'}[tag])
 stages=[[],[],[],[],[]];audit={}
 for m in ratios:
  p=S//m
  lowX,hX,no=lower(X,p,True,S);lowY,hY,_=lower(Y,p);lowZ,hZ,_=lower(Z,p)
  upperX=m*gcd(p,w)*(p//gcd(p,w)//2)
  cuts=[True,False,False,False,False]
  old=[];passed=[]
  for row in cases(o.moves,tag,p,I):
   z,r,t,L,V,U=row
   K,rem=divmod(t*E+r*F,p);assert not rem
   C=gcd(r,t,K)
   if (a*b*c%2 and C%2) or C*m>P or not margin(o.moves,tag,p,row,m*C) or not integer_ok(a,E,F,p,m,o.g,r,t):continue
   old.append((z,r,t,K,C,L,V,U))
   if no or L<lowX or L%hX or L>upperX:continue
   cuts[1]=True
   if V<lowY or U<lowZ or V%hY or U%hZ:continue
   cuts[2]=True
   if (2*w)%p==0 or (3*w)%p==0:continue
   cuts[3]=True
   if family(o.moves):continue
   cuts[4]=True
   passed.append((z,r,t,K,C))
  assert old
  for i,y in enumerate(cuts):
   if y:stages[i].append(m)
  audit[m]=dict(p=p,lanes=[X,Y,Z],lower=[lowX,lowY,lowZ],upper=upperX,cap_failure=no,old=old,retained=passed,order=p//gcd(p,w))
 return stages,audit
def evaluate():
 parent=json.loads((root/'Baseline/benchmark.json').read_bytes())
 examples={};reports={};ct=0;singles=0
 totals={z:[[0,0]for _ in range(5)]for z in 'AHB'}
 for name in ('old','new','stress'):
  f=root/'Baseline/reference'/(name+'.csv')
  meta=parent['reference'][name]
  assert sha(f)==meta['hash']
  baseline=hashlib.sha256();changes=hashlib.sha256();nr=0;seen=0
  with f.open(encoding='utf-8-sig')as fh:
   rows=csv.reader(fh);next(rows)
   for row in rows:
    a,b,c,p,q,tag,L,plus,minus,triples,tR,tT,five,widths,gaps,primes=row
    ct+=1;nr+=1;singles+=len(tag)==1
    if len(tag)!=1 or int(triples) or not primes:continue
    m=tuple(map(int,row[:3]));o=Ring(*m);I=initial(m,o.k*o.H)
    cols,_=run(o,tag,I,list(map(int,primes.split())))
    baseline.update((json.dumps(cols,separators=(',',':'))+'\n').encode())
    if not cols[-1]:continue
    seen+=1
    cuts,info=advance(o,tag,cols[-1],I)
    changes.update((json.dumps([m,tag,cuts],separators=(',',':'))+'\n').encode())
    for i,rs in enumerate(cuts):
     totals[tag][i][0]+=bool(rs);totals[tag][i][1]+=any(j%2==0 for j in rs)
     if i and len(rs)<len(cuts[i-1]) and tag+str(i) not in examples:
      examples[tag+str(i)]=[m,cuts,info]
  assert baseline.hexdigest()==meta['decisions']
  reports[name]=dict(hash=sha(f),baseline=baseline.hexdigest(),new=changes.hexdigest(),rows=nr,screened=seen)
  print(name,totals,flush=True)
 assert (ct,singles)==(parent['rows'],parent['singles'])
 for tag in 'AHB':assert totals[tag][0]==parent['totals'][tag][-1]
 controls=[]
 for m,tag in [((53,110,127),'H'),((75,153,169),'H'),((64,136,163),'H'),((89,180,191),'H'),((30,62,69),'A'),((60,127,153),'B')]:
  o=Ring(*m);I=initial(m,o.k*o.H);ch=checks(m)
  cuts,info=advance(o,tag,ch['branches'][tag]['final'],I)
  controls.append(dict(m=m,tag=tag,n=o.k*o.H,scores=I,parent=ch['branches'][tag],cuts=cuts,info=info))
 return dict(rows=ct,singles=singles,files=reports,counts=totals,examples=examples,controls=controls)
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Do not use -O')
 data=evaluate()
 s=json.dumps(data,ensure_ascii=False,indent=1)
 file=root/'Evidence/phase.json'
 if '--save' in sys.argv:file.write_text(s,encoding='utf8',newline='\n')
 else:assert s==file.read_text('utf8')
 print('PASS',sha(file))

