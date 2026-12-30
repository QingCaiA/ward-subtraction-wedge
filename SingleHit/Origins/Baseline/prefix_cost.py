"""Optional test at n=kH. All arithmetic is integral. Uses only the three moves."""
from math import gcd

def initial(moves,at):
    # Process a bits at a time under NOR. Only the last c bits are live.
    a,b,c=moves
    span=b+c;H=a+c
    block=(1<<a)-1
    target=at+span
    history=0;window=0
    for i in range(0,target,a):
        x=~(history|(history>>(c-a))|(history>>(c-b)))&block
        history=(history>>a)|(x<<(c-a))
        if i+a>at:window|=x<<(i-at) if i>=at else x>>(at-i)
    def I(S,m):
        return (window&((1<<S)-1)).bit_count()-(window&(window>>(S-m))&((1<<m)-1)).bit_count()
    return (I(a+b,c),I(H,b),I(b+c,a))

def counts(S,m,d,z,early):
    """Solve m*r = S*z (mod d), 0<r<=d-2z, Y=(S*z-m*r)/d >= early."""
    g=gcd(m,d)
    if S*z%g:return
    stride=d//g
    first=((S*z//g)*pow(m//g,-1,stride))%stride or stride
    for r in range(first,min(d-2*z,(S*z-d*early)//m)+1,stride):
        yield r,(S*z-m*r)//d

def fits(moves,tag,d,scores):
    a,b,c=moves
    A,H,B=scores
    u,v,w,s,e,f={'A':(a,b,c,A,H,B),'H':(a,c,b,H,A,B),'B':(b,c,a,B,A,H)}[tag]
    S=u+v
    if S%d:raise ValueError('d must divide S')
    j=S//d
    for z in range(max(0,-(-s//j)),(d-1)//2+1):
        X=z*j
        for r,Y in counts(u+w,v,d,z,e):
            for t,W in counts(v+w,u,d,z,f):
                if abs((Y-e)-(W-f))<=X-s<=Y-e+W-f:
                    return z,r,t,X,Y,W
    return None

def test(moves):
    from solve import Ring
    o=Ring(*moves)
    n=o.k*o.H;I=initial(moves,n)
    out={}
    for tag,S in zip('AHB',(o.A,o.H,o.B)):
        out[tag]=[dict(**w,counts=fit)for w in o.screen(tag) if (fit:=fits(moves,tag,w['shift'],I))]
    return dict(moves=moves,start=n,I=I,remaining=out,conditional_no_even={t:all(w['prime']!=2 for w in z)for t,z in out.items()})

if __name__=='__main__':
    from argparse import ArgumentParser
    import json
    p=ArgumentParser(description=__doc__)
    p.add_argument('moves',nargs=3,type=int)
    args=p.parse_args()
    print(json.dumps(test(args.moves),indent=2))
