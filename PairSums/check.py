"""Deterministic independent reproduction. Python 3.11+, standard library only."""
import sys,math,collections,itertools,json,csv
from pathlib import Path
if not __debug__: raise RuntimeError('Use a normal Python interpreter')
mex=bytes(min(set(range(4))-{i,j,k}) for i,j,k in itertools.product(range(5),repeat=3))
def inputs():
    for W in range(3,45):
        for x in range(1,(W-1)//2+1):
            for r in range(x+1,W):
                k=2
                while True:
                    a=k*W+r-x;b=2*a+x;c=b+W
                    if c>220:break
                    yield a,b,c
                    k+=1
def periodic(z,c):
    # Last complete c-letter state, nearest previous complete return at a nonnegative position.
    i=z.rfind(z[-c:],0,len(z)-1)
    if i<0:return None
    p=len(z)-c-i
    q=i
    while q and z[q-1]==z[q-1+p]:q-=1
    assert z[q:-p]==z[q+p:] and (q==0 or z[q-1]!=z[q-1+p])
    assert z.find(z[q:q+c],q+1)==q+p
    return p,q
def solve(a,b,c):
    G=bytearray([4])*c
    O=bytearray(c)
    n=8*c
    while True:
        for i in range(len(G),n+c):
            G.append(mex[25*G[i-a]+5*G[i-b]+G[i-c]])
            O.append(1-int(bool(O[i-a]|O[i-b]|O[i-c])))
            assert (G[i]==0)==bool(O[i])
        pg=periodic(G[c:],c);po=periodic(O[c:],c)
        if pg and po:
            p,q=po;P,Q=pg
            assert p==P
            if n>max(q,Q)+4*(b+c)+4*c: return p,q,Q,O[c:]
        n*=2
def screen(a,b,c,u,v,w):
    S=u+v;X=u+w;Y=v+w
    g=math.gcd(a,b,c);x=b-2*a;W=c-b;r=(b-a)%W
    D=W-2*min(x,r-x);old=[];margin=[];new=[]
    for m in range(2,S//g+1):
        d=S//m
        if S%m or d%g or any(i%d==0 for i in (a,b,c,a+b+c,X,Y)):continue
        old.append(m)
        if not (m*g<=a and 2*m*g<d and X%d!=Y%d and
            all(m*g<=z%d<=d-m*g for z in (X,Y))):continue
        margin.append(m)
        if a in (u,v) and m*g>D: continue
        new.append(m)
    return old,margin,new
def evaluate(a,b,c):
    opts={'A':(a,b,c),'H':(a,c,b),'B':(b,c,a)}
    g=math.gcd(a,b,c);x=b-2*a;W=c-b;k,r=divmod(b-a,W)
    D=W-2*min(x,r-x);H=a+c;M=k*H
    p,q,Q,o=solve(a,b,c)
    hits=''.join(tag for tag,(u,v,w) in opts.items() if (u+v)%p==0)
    assert hits
    # Existence of forced ancestors on the entire cut is checked without using the row formula.
    def active(t):return o[t]!=o[t-W]
    j={t for t in range(M,M+c) if active(t)}
    seeds={i for i in range(W) if min(x,r-x)<=i<max(x,r-x) or i>=r}
    assert len(seeds)==D and seeds=={t-M for t in j if t<M+W}
    via=set()
    for i in seeds:
        if i<x:
            h=M+i-b
            assert active(h) and active(h+a) and h+a+c==M+i+a+W
            via.add(h+a+c)
        via.add(M+i)
    for t in sorted(j): assert t in via or any(t-d in j for d in (a,b,c))
    triples=[t for t in range(q,q+p) if o[t] and o[t+a+b-c] and o[t+b+c-a]]
    if triples:assert p==H and all(t%H<W and o[t+2*b] for t in triples)
    assert p==math.gcd(*(sum(opts[h][:2]) for h in hits))
    if len(hits)>1:return hits,None
    tag=hits;u,v,w=opts[tag]
    S=u+v
    R={i for i in range(p) if o[q+i] and not o[q+i+u+w]}
    T={i for i in range(p) if o[q+i+u] and not o[q+i+w]}
    assert R and T and any((i+u+w)%p in T for i in R)
    assert any((i+v+w)%p in R for i in T)
    L=min(min((i-j)%p,(j-i)%p) for i in R for j in T)
    plus=sum((i-L)%p in T for i in R)*(S//p)
    minus=sum((j-L)%p in R for j in T)*(S//p)
    assert L>=1 and max(plus,minus)==1
    old,margin,new=screen(a,b,c,u,v,w)
    return hits,[a,b,c,g,tag,p,q,Q,D,L,plus,minus,len(triples),
                 len(old),len(margin),len(new),' '.join(str(i) for i in new)]
def main():
    total=collections.Counter();report=collections.defaultdict(collections.Counter)
    rows=[]
    for a,b,c in sorted(inputs()):
        tag,row=evaluate(a,b,c);total[tag]+=1
        if not row:continue
        rows.append(row)
        stat=report[tag];stat['single']+=1
        for i,k in [(13,'base'),(14,'margin'),(15,'all')]:
            stat[k+'_closed']+=row[i]==0
            stat[k+'_candidates']+=row[i]
        stat['three_positions']+=bool(row[12])
        stat['combined']+=bool(row[12] or not row[15])
        stat['width_improves']+=row[14]>row[15]
        stat['nonprimitive']+=row[3]>1
    assert len(rows)==9389
    print(json.dumps(dict(scope='c<=220',total=sum(total.values()),branches=total,results=report),
                     sort_keys=True,indent=2))
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open('x',encoding='utf8',newline='') as f:
            out=csv.writer(f)
            out.writerow('a b c gcd hit p qO qG width L plus minus triples oldCount marginCount finalCount remainingM'.split())
            out.writerows(rows)
if __name__=='__main__':main()
