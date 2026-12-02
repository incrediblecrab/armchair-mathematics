```python
from itertools import product, combinations
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, prod
from sympy import Matrix, eye

def add(x,y,t=1): return tuple(a+t*b for a,b in zip(x,y))
def sc(k,x): return tuple(k*a for a in x)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
e=[tuple(int(i==j) for j in range(4)) for i in range(4)]
axes=[sc(s,x) for x in e for s in (2,-2)]
short=axes+list(product((1,-1),repeat=4))
long=[add(sc(s,e[i]),e[j],t) for i,j in combinations(range(4),2) for s,t in product((2,-2),repeat=2)]
roots=short+long
a=[add(sc(2,e[1]),e[2],-2),add(sc(2,e[2]),e[3],-2),sc(2,e[3]),(1,-1,-1,-1)]
b=[add(sc(2,e[0]),e[1],-2),*a[:3]]
iv=Matrix(a).T.inv()
rc={r:tuple(map(int,iv*Matrix(r))) for r in roots}
def refl(r,s): return add(r,s,-(2*dot(r,s)//dot(s,s)))
def tr(s): return tuple(rc[refl(r,s)] for r in a)
def perm(s): return tuple(roots.index(refl(r,s)) for r in roots)
def enum(gens):
    S=list(map(perm,gens)); I=tuple(range(48)); W=[I]; ws={I}
    for w in W:
        for s in S:
            u=tuple(s[k] for k in w)
            if u not in ws: ws.add(u); W.append(u)
    out=[]; seen=set()
    for w in W:
        if w in seen: continue
        cl=[w]; seen.add(w)
        for t in cl:
            for s in S:
                u=tuple(s[t[k]] for k in s)
                if u not in seen: seen.add(u); cl.append(u)
        out.append((w,len(cl)))
    return W,out
Ws,cls=enum(a); Wh,ch=enum(b)
print("Weyl group orders and class counts:",len(Ws),len(cls),len(Wh),len(ch))
def act(m,z,d): return tuple(dot(r,z)%d for r in m)
def canonical(gens):
    T=list(map(tr,gens)); cache={}
    def canon(z,d):
        h=gcd(d,*z); z=tuple(x//h for x in z); d//=h
        if (d,z) not in cache:
            orb=[z]; seen={z}
            for t in orb:
                for s in T:
                    v=act(s,t,d)
                    if v not in seen: seen.add(v); orb.append(v)
            k=(d,min(orb))
            for t in orb: cache[d,t]=k
        return cache[d,z]
    return canon
cg,chh=canonical(a),canonical(b)
def torus(w):
    M=Matrix([rc[roots[w[roots.index(r)]]] for r in a])
    L=2*M-eye(4); d=abs(int(L.det()))
    A=L.inv()*d; V=[tuple(int(x)%d for x in v) for v in A.columnspace()]
    ts=[(0,)*4]; seen=set(ts)
    for t in ts:
        for v in V:
            z=tuple((x+y)%d for x,y in zip(t,v))
            if z not in seen: seen.add(z); ts.append(z)
    assert len(ts)==d
    return d,ts
def series(cs,N,can,rr):
    m=Counter()
    for w,n in cs:
        d,ts=torus(w)
        for t in ts: m[can(t,d)]+=Fraction(n,N*d)
    assert sum(m.values())==1
    out={}
    for (d,t),v in m.items():
        van=[r for r in rr if dot(rc[r],t)%d==0]
        C=2**len(van)/v;assert C.denominator==1
        out[d,t]=int(C)
    return out
GG=series(cls,len(Ws),cg,roots); HH=series(ch,len(Wh),chh,long+axes)
print("Semisimple class counts:",len(GG),len(HH))
for (d,t),C in sorted(GG.items()):
    hv=[(u,h) for (dd,u),h in sorted(HH.items()) if cg(u,dd)==(d,t)]
    dims=tuple(2+sum(dot(rc[r],t)%d==0 for r in R) for R in (short,long))
    print("order",d,"t",t,"C_G",C,"fixed-space dimensions",dims,
          "H centralizers",[h for u,h in hv],
          "fixed cosets",sum(C//h for u,h in hv))
```
