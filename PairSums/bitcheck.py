"""Independent bit planes for mex and an exhaustive positive return search, c <= 220.
Does not import the scalar implementation. Checks all rows rather than resampling.
"""
from pathlib import Path
from collections import Counter
from math import gcd
from itertools import product
import re, csv, json
root=Path(__file__).resolve().parent
def require(x,data):
    if not x:raise ValueError(data)
def inputs():
    for c in range(3,221):
        for b in range(2,c):
            for a in range(1,(b+1)//2):
                x=b-2*a
                W=c-b
                if 0<2*x<W and b-a>=2*W and x<(b-a)%W:yield a,b,c
def play(a,b,c):
    f=[0]*4
    N=0
    mask=(1<<c)-1
    def extend(target):
        nonlocal N
        while N<target:
            free=((1<<a)-1)<<N
            for j in range(4):
                old=f[j]
                blocked=(old<<a)|(old<<b)|(old<<c)
                f[j]=old|(free&~blocked)
                free&=blocked
            require(not free,('mex',a,b,c,N))
            N+=a
    def test(p,Z):
        return all((((u>>(N-c))^(u>>(N-c-p)))&mask)==0 for u in Z)
    def onset(p,Z):
        return max(((u^(u>>p))&((1<<(N-p))-1)).bit_length()for u in Z)
    extend(6*c)
    while not any(test(j,f) for j in (a+b,a+c,b+c)):extend(2*N)
    # Find the first positive return independently in each alphabet, even for nondivisors.
    p=next(i for i in range(1,b+c+1) if test(i,f))
    p0=next(i for i in range(1,b+c+1) if test(i,f[:1]))
    q=onset(p0,f[:1]);Q=onset(p,f)
    require(p==p0 and 0<q<=Q,('period',a,b,c,p,p0,q,Q))
    extend(max(Q+3*(b+c),308))
    require(test(p,f) and onset(p,f)==Q and onset(p,f[:1])==q,('tail',a,b,c))
    return p,q,Q,f
def counts(a,b,c,S):
    g=gcd(a,b,c)
    X,Y=sorted({a+b,a+c,b+c}-{S})
    x=b-2*a;W=c-b
    D=W-2*min(x,a%W)
    base=margin=0;remain=[]
    for d in range(1,S):
        if d%g or S%d or any(t%d==0 for t in (a,b,c,a+b+c,X,Y)):continue
        base+=1;m=S//d
        if X%d==Y%d or any(min(t%d,d-t%d)<m*g for t in (X,Y)):continue
        if m*g>a or 2*m*g>=d:continue
        margin+=1
        if S!=b+c and m*g>D:continue
        remain.append(m)
    return [base,margin,len(remain),' '.join(map(str,reversed(remain)))]
def verify():
    with (root/'regression.csv').open(encoding='utf8') as f:
        rd=csv.reader(f);next(rd)
        entries={tuple(map(int,r[:3])):r[3:] for r in rd}
    require(len(entries)==9389,'table length')
    tally=Counter();hits=Counter()
    for a,b,c in inputs():
        p,q,Q,F=play(a,b,c)
        if (a,b,c)==(12,25,30):
            s=(root/'研究结论.md').read_text('utf8')
            text=''.join(re.findall('^[0-3]{44}$',s,re.M))
            actual=''.join(str(next(j for j in range(4) if F[j]>>i&1)) for i in range(308))
            require(text==actual and (p,q,Q)==(42,199,236),'sample certificate')
            demo=json.loads((root/'验收/example.json').read_text('utf8'))['ordinary']
            for name,j,z in [('O',q,''.join(str(int(t=='0'))for t in actual)),('G',Q,actual)]:
                require(demo[name]['whole_state']==z[j:j+c]==z[j+p:j+p+c] and
                        z.find(z[j:j+c],j+1)==j+p and z[j-1]!=z[j+p-1],name)
        branches=[(k,u,v,w)for k,u,v,w in [('A',a,b,c),('H',a,c,b),('B',b,c,a)]if (u+v)%p==0]
        tag=''.join(r[0]for r in branches)
        hits[tag]+=1
        require(branches and gcd(*(u+v for _,u,v,w in branches))==p,('hits',a,b,c,p))
        o=F[0]>>q
        m=(1<<p)-1
        triple=(o&(o>>(a+b-c))&(o>>(b+c-a))&m).bit_count()
        require(not triple or p==a+c,('three',a,b,c))
        if len(tag)>1:continue
        _,u,v,w=branches[0]
        R=(o&~(o>>(u+w)))&m
        T=((o>>u)&~(o>>w))&m
        require(R and T,'no mark')
        RR=R|(R<<p);TT=T|(T<<p)
        require((TT>>((u+w)%p))&R and (RR>>((v+w)%p))&T,'turn')
        for L in range(1,p+1):
            pos=((RR>>L)&T).bit_count();neg=((TT>>L)&R).bit_count()
            if pos+neg:break
        g=gcd(a,b,c);W=c-b
        C=counts(a,b,c,p)
        row=[g,tag,p,q,Q,W-2*min(b-2*a,a%W),L,pos,neg,triple,*C]
        require(list(map(str,row))==entries.pop((a,b,c)),(a,b,c,row))
        tally.update(dict(single=1,base=(C[0]==0),margin=(C[1]==0),arithmetic=(C[2]==0),
            triple=triple>0,combined=bool(triple or C[2]==0),nonprimitive=g>1))
    require(not entries and sum(hits.values())==10833,'coverage')
    print(json.dumps(dict(status='PASS',total=sum(hits.values()),hits=hits,counts=tally,
                          example_nim_digits=308),indent=2,sort_keys=True))
if __name__=='__main__':verify()
