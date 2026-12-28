"""Arithmetic alternatives first, then an independent ordinary play certificate for one input."""
import argparse, math, json
from check import solve, screen
def inspect(a,b,c,only):
    x=b-2*a; W=c-b
    if not 0<a<b<c or not 0<2*x<W or (b-a)//W<2 or (b-a)%W<=x:
        raise ValueError('outside the requested region')
    k,r=divmod(b-a,W)
    choices={'A':(a,b,c),'H':(a,c,b),'B':(b,c,a)}
    out=dict(a=a,b=b,c=c,x=x,W=W,k=k,r=r,g=math.gcd(a,b,c),width=W-2*min(x,r-x))
    out['hypothetical_single']={}
    for tag,(u,v,w) in choices.items():
        _,_,ms=screen(a,b,c,u,v,w)
        out['hypothetical_single'][tag]=dict(S=u+v,remaining_proper_candidates=[dict(m=m,d=(u+v)//m)for m in ms])
    if only:return out
    p,q,Q,o=solve(a,b,c)
    G=bytearray([4])*c
    for n in range(len(o)):
        moves={G[n+c-t] for t in (a,b,c) if n>=t}
        G.append(min(set(range(4))-moves))
    G=G[c:]
    assert all(o[n]==(G[n]==0) for n in range(len(G)))
    def cert(z,j):
        assert j>=1
        assert z[j-1]!=z[j+p-1]
        state=z[j:j+c]
        assert state==z[j+p:j+p+c] and z.find(state,j+1)==j+p
        return dict(start=j,first_return=j+p,length=c,previous_pair=[z[j-1],z[j+p-1]],
                    whole_state=''.join(str(i) for i in state),returned_state=''.join(str(i) for i in z[j+p:j+p+c]))
    hits={t:u+v for t,(u,v,w) in choices.items()if (u+v)%p==0}
    out['ordinary']=dict(p=p,qO=q,qG=Q,hits=hits,gcd=math.gcd(*hits.values()),
                         O=cert(o,q),G=cert(G,Q),
                         triple=[n for n in range(q,q+p) if o[n] and o[n+a+b-c] and o[n+b+c-a]])
    if len(hits)==1:
        tag=next(iter(hits));u,v,w=choices[tag]
        R=lambda n: o[n] and not o[n+u+w]
        T=lambda n: o[n+u] and not o[n+w]
        for L in range(1,p+1):
            ps=[i for i in range(q+L,q+L+u+v) if R(i) and T(i-L)]
            ms=[i for i in range(q+L,q+L+u+v) if T(i) and R(i-L)]
            if ps or ms:
                out['ordinary']['first_contact']=dict(L=L,window=[q+L,q+L+u+v],plus=ps,minus=ms)
                break
    return out
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    for v in 'abc':ap.add_argument(v,type=int)
    ap.add_argument('--arithmetic-only',action='store_true')
    args=ap.parse_args()
    print(json.dumps(inspect(args.a,args.b,args.c,args.arithmetic_only),ensure_ascii=False,indent=2))
