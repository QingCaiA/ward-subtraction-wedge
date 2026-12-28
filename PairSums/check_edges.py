"""Local checks of the two numerical examples in the first review and a root check."""
import json
def require(x):
    if not x: raise ValueError('edge regression failed')
def play(a,b,c,N,L):
    p=[0]*(N+c)
    for j in range(c,N+c):p[j]=int(not(p[j-a] or p[j-b] or p[j-c]))
    def o(n):return p[c+n] if 0<=n<N else 0
    def J(n):return o(n)!=o(n-L)
    return o,J
f,j=play(7,15,18,110,1)
h=[n for n in [67+7,67+15,67+18] if j(n)]
u=[n for n in [67-7,67-15,67-18] if j(n)]
require(j(67) and not h and u==[52] and j(59) and j(70))
g,k=play(11,24,29,120,5)
require(all(k(n)for n in [57,68,81,97]))
require(all(g(n) for n in [57,63,76,97]) and not any(g(n)for n in [52,68,81,92]))
a,b,c=14,29,35
q,S,L,t=188,49,3,197
o,m=play(a,b,c,480,L)
require(o(t) and not o(t+a+b) and o(t-L+a) and not o(t-L+b))
require(all(o(n+S)==o(n)for n in range(q,480-S)))
def roots(n):
    seen=set();stack=[n]
    while stack:
        t=stack.pop()
        if t<0 or t in seen or not m(t):continue
        seen.add(t)
        if t>=L:stack.extend([t-a,t-b,t-c])
    return sorted(j for j in seen if j<L)
r=roots(t)
require(r==[1] and roots(t+S)==r)
print(json.dumps(dict(dead=dict(steps=[7,15,18],heap=67,children=h,parents=u),
    notch=dict(steps=[11,24,29],lag=5,paths=[[57,81],[57,68,97]]),
    inner=dict(steps=[a,b,c],lag=3,contact=t,roots=r)),indent=2))
