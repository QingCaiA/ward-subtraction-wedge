"""Evaluate the R41 closed formulas on their proved domain. No heap enumeration."""
from argparse import ArgumentParser
from math import gcd
import json

def evaluate(a:int,b:int,c:int):
    if not (0<a and 2*a<b<c): raise ValueError("需要 0<a 且 2a<b<c")
    W,x=c-b,b-2*a
    k,r=divmod(b-a,W)
    if not (0<2*x<W and k>=2 and x<r<W): raise ValueError("超出 R41 扩展域")
    h,s=divmod(W,r)
    z=r-x
    g=gcd(a,b,c)
    supply=W-r+min(z,2*max(0,r-2*x))
    inside=h>=2 and s<=x and 2*x+s<=r
    out=dict(a=a,b=b,c=c,x=x,W=W,k=k,r=r,h=h,s=s,g=g,inside=inside,supply=supply)
    if not inside:
        out["conditional"]="若只命中 H 且 p<H，则 H/p 不超过下列上界"
        out["upperIfShort"]=min((W-2*x)//g,supply//(2*g))
        return out
    A,H,B=a+b,a+c,b+c
    T=h*k
    p=2*x if r==2*x else W if h==2 and r==2*x+s else H
    q=(T-1)*H+c+W if s==0 else (T+2*k+1)*H+a+2*r-x
    Q=q+(2*a if s and r>3*x else a)
    hits={key:v for key,v in zip("AHB",[A,H,B]) if v%p==0}
    assert p==gcd(*hits.values())
    out.update(p=p,qO=q,qG=Q,hits=hits)
    return out

def losing(data:dict,n:int):
    """Read the complete ordinary outcome word by blocks, including the prefix."""
    if not data["inside"]:raise ValueError("此输入不在本轮行公式范围内")
    if n<0:return False
    a,b,c,x,W,k,r,h,s=(data[t] for t in "a b c x W k r h s".split())
    j,t=divmod(n,a+c)
    T=h*k
    z=r-x
    def band(m,i):return i%r>=z and (i//r+1)*k<=m
    if 2*a<=t<c:
        v=t-2*a
        if v<x:return v+s<x or j<T+2
        return band(j,v-x) or (z-s<=v-x<z and j>=T+k+2)
    l,i=divmod(t-c if t>=c else t%a,W)
    m=j+l
    D=band(m,i) or (z-s<=i<z and m>=T+k+1)
    U=D or (r+z-s<=i<r+z and m>=T+2*k+2)
    if t>=c:return D
    if t>=a:return U and not (r-s<=i<r and m>=T+k+2)
    return not U

def nim_late(data:dict,n:int):
    if not data["inside"] or n<data["qO"]+data["a"]:
        raise ValueError("此 SG 读法只用于分区内 n≥qO+a")
    a=data['a']
    if losing(data,n):return 0
    if losing(data,n-a):return 1
    return 2 if losing(data,n-2*a) else 3

if __name__=="__main__":
    parser=ArgumentParser(description="R41 两次带余除法的周期和起点")
    parser.add_argument("moves",type=int,nargs=3,metavar="步长")
    parser.add_argument("--heap",type=int,nargs="+",metavar="堆号")
    args=parser.parse_args()
    try:
        data=evaluate(*args.moves)
        if args.heap:
            if any(n<0 for n in args.heap):raise ValueError("堆号须非负")
            if not data['inside']:raise ValueError("输入超出本轮分区，不能按行公式读堆")
            data['heaps']=[dict(n=n,loss=losing(data,n),
                SG=nim_late(data,n) if n>=data['qO']+data['a'] else None) for n in args.heap]
        print(json.dumps(data,ensure_ascii=False,indent=2))
    except ValueError as e:
        parser.error(str(e))

