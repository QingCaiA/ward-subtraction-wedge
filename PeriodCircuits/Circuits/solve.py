"""R41. python -B -X utf8 solve.py 18 37 44 --heap 489 520 --details"""
from math import gcd
from collections import Counter
from argparse import ArgumentParser
import json

def prime_parts(n):
    i=2
    while i*i<=n:
        if n%i==0:
            yield i
            while n%i==0:n//=i
        i+=1
    if n>1:yield n

def frequency(E,F,d,L):
    """Exact finite test Wedge.Walk.Check. Return one numerator/denominator certificate."""
    common=gcd(F-E,d)
    step=d//common
    inv=pow((F-E)//common,-1,step)
    for N in range(2,d+1):
        if N*E%common:continue
        start=(-(N*E//common)*inv)%step or step
        for R in range(start,N,step):
            for n in range(1,N):
                k,t=divmod(n*R,N)
                if t==0:continue
                base=n*E+k*(F-E)
                if min(base%d,(-base)%d,(base+F-E)%d,(-base-F+E)%d)<L:break
            else:return (N,R)
    return None

class Ring:
    def __init__(self,a,b,c):
        x,W,P=b-2*a,c-b,b-a
        if not (0<a<b<c and 0<2*x<W and P//W>=2 and x<P%W<W):
            raise ValueError('输入不在 R41 扩展域')
        k,r=divmod(P,W)
        self.moves=a,b,c
        self.x,self.W,self.k,self.r,self.g=x,W,k,r,gcd(a,b,c)
        self.A,self.H,self.B=a+b,a+c,b+c
        # Least set in the W-circle. Only new residues need processing.
        C=set(range(r-x,r))
        todo=list(C)
        while todo:
            i=todo.pop()
            if x<=i<W-x and (i+r)%W not in C:
                C.add((i+r)%W);todo.append((i+r)%W)
        self.C=C
        self.conflict=next(((i,(i+x)%W)for i in sorted(C)if (i+x)%W in C),None)
        self.cache={}
        if self.conflict:return
        # New(j,i). Each state has a unique predecessor except at the initial strip.
        T={i:0 for i in range(a-W,a-W+x)}
        todo=list(T)
        while todo:
            i=todo.pop()
            if i>=W:j=i-W
            elif x<=i<W-x:j=P-W+i
            else:continue
            if j in T:raise ArithmeticError('重复前驱')
            T[j]=T[i]+1;todo.append(j)
        self.T=T
        self.j,self.t=max((j,i)for i,j in T.items())
        self.pair=next((i for i in range(a-x)if i not in T and i+x not in T),None)
        self.p=self.H if self.pair is not None else 2*self.g
        self.q=self.j*self.H+c+self.t+1
        self.N=(self.j+1)*self.H
        self.J=[i for i in range(x)if T.get(i)==self.j and self.sg(self.N+i)==2]
        self.Q=self.N+b+self.J[-1]+1 if self.J else self.q+a

    def loss(self,n):
        if self.conflict:raise ValueError('超出圆周分离条件')
        if n<0:return False
        a,b,c=self.moves
        j,t=divmod(n,self.H)
        def D(i):return i in self.T and self.T[i]<j
        if t<a:return not D(t)
        if t<2*a:return t-a>=self.x and D(t-a)
        if t<b:return True
        if t<c:return t-b>=self.x and D(t-b)
        return D(t-c)

    def sg(self,n):
        if n<0:raise ValueError('负堆无 SG 值')
        if self.conflict:raise ValueError('超出圆周分离条件')
        if hasattr(self,'Q') and n>=self.Q:n=self.Q+(n-self.Q)%self.p
        a,b,c=self.moves
        stack=[n]
        while stack:
            t=stack[-1]
            if t in self.cache:stack.pop();continue
            if self.loss(t):v=0
            elif self.loss(t-a):v=1
            elif t<c:v=2
            elif t-a not in self.cache:stack.append(t-a);continue
            elif self.cache[t-a]==2:v=3
            elif self.cache[t-a]!=1:v=2
            elif t-b not in self.cache:stack.append(t-b);continue
            else:v=3 if self.cache[t-b]==2 else 2
            self.cache[t]=v;stack.pop()
        return self.cache[n]

    def screen(self,tag):
        a,b,c=self.moves
        A,H,B=self.A,self.H,self.B
        x,W,r,g=self.x,self.W,self.r,self.g
        h,s=divmod(W,r)
        if h>=2 and s<=x and 2*x+s<=r:return []
        if self.conflict is None:return []
        S,E,F={'A':(A,H,B),'H':(H,A,B),'B':(B,A,H)}[tag]
        answer=[]
        for j in prime_parts(S//g):
            d=S//j
            if any(t%d==0 for t in (a,b,c,a+b+c,E,F)):continue
            if E%d==F%d or min(E%d,F%d,(-E)%d,(-F)%d)<j*g:continue
            Y=W-2*x
            if j*g>Y:continue
            if tag!='H' and j*g>min(x,r-x,W-r):continue
            if tag!='B' and (j-1)*gcd(d,W)>=Y:continue
            if tag=='H':
                if 2*j*g>W-r+min(r-x,2*max(r-2*x,0)):continue
                G=gcd(H,B)
                avail=Counter(i%G for i in range(x,W)if i<r-x or i>=r)
                need=Counter((i*d)%G for i in range(j))
                if not any(all(avail[(m+t)%G]>=v for t,v in need.items())for m in avail):continue
            test=frequency(E,F,d,j*g)
            if test:answer.append(dict(prime=j,shift=d,NR=test))
        return answer

    def report(self,details=False,heaps=()):
        a,b,c=self.moves
        r=dict(moves=self.moves,W=self.W,x=self.x,k=self.k,r=self.r,conflict=self.conflict)
        if details:r['C']=sorted(self.C)
        if self.conflict:
            s={t:self.screen(t) for t in 'AHB'}
            r.update(candidates=s,conditional_no_even={t:all(y['prime']!=2 for y in z)for t,z in s.items()},
                     gcd_certified=not any(s.values()),
                     note='按假设的单命中支列必要候选。非空仅表示未排除。这里不判定实际分支。')
            if heaps:r['heap_note']='分离条件失败，未使用行公式。'
        else:
            r.update(period=self.p,qO=self.q,qG=self.Q,hits='H' if self.pair is not None else 'AHB',
                     j=self.j,t=self.t,pair=self.pair,J=self.J,gcd_certified=True)
            if details:r['entry']=dict(sorted(self.T.items()))
            if heaps:r['heaps']=[dict(n=n,loss=self.loss(n),SG=self.sg(n))for n in heaps]
        return r

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('moves',nargs=3,type=int)
    parser.add_argument('--details',action='store_true')
    parser.add_argument('--heap',type=int,nargs='*',default=[])
    args=parser.parse_args()
    print(json.dumps(Ring(*args.moves).report(args.details,args.heap),ensure_ascii=False,indent=2))
