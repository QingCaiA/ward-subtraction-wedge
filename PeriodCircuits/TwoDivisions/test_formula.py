"""Cross-check the calculator at small heaps and very large indices by independent mex."""
from itertools import product
from random import Random
from formula import evaluate, losing, nim_late

def test():
    if not __debug__:raise RuntimeError("Use Python without -O")
    rng=Random(101)
    count=sites=0
    for x,s,r,h,k in product(range(1,4),range(4),range(2,11),range(2,5),[2,3]):
        if s>x or 2*x+s>r: continue
        W=h*r+s
        a=k*W+r-x
        b=2*a+x
        c=b+W
        d=evaluate(a,b,c)
        assert d['inside']
        p,q,Q=[d[t] for t in ('p','qO','qG')]
        G=bytearray()
        for i in range(Q+p+c):
            opts={G[i-j]for j in (a,b,c) if i>=j}
            v=next(u for u in range(4) if u not in opts)
            G.append(v)
            assert losing(d,i)==(v==0)
            if i>=q+a: assert nim_late(d,i)==v
        assert G[Q:Q+c]==G[Q+p:Q+p+c] and G[Q-1]!=G[Q+p-1]
        for i in range(12):
            n=rng.randint(10**28,10**80)
            assert nim_late(d,n)==G[Q+(n-Q)%p]
        count+=1
        sites+=len(G)
    assert not evaluate(18,37,44)['inside']
    assert (count,sites)==(294,890573)
    print('PASS cases=%d heaps=%d large=%d'%(count,sites,12*count))
if __name__=='__main__':test()

