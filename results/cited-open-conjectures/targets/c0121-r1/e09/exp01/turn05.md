```python
from functools import cache
from math import comb
from fractions import Fraction
from itertools import product
import sympy as sp

A,B,C,D,E,F = x = sp.symbols("A B C D E F")
seed = dict(zip(((0,2),(2,4),(4,6),(0,6),(0,4),(6,8)),x))
target = ((1,5),(5,7),(1,7),(0,7),(1,3),(3,5))
@cache
def p(i,j):
    if j-i in (1,8):
        return sp.Integer(1)
    if (i,j) in seed:
        return seed[i,j]
    for (l,r),z in seed.items():
        if i<l<j<r or l<i<r<j:
            a,b,c,d = sorted((i,j,l,r))
            return sp.cancel((p(a,b)*p(c,d)+p(a,d)*p(b,c))/z)
    raise AssertionError((i,j))

pairs = [sp.fraction(p(*ij)) for ij in target]
den = [sp.Poly(q,*x).monoms()[0] for _,q in pairs]
terms = [sp.Poly(q,A,B,C,F,D,E).terms() for q,_ in pairs]
rad = 1024
def part(i,a,b,c,f):
    return [(rad*d+e,int(z)) for (aa,bb,cc,ff,d,e),z in terms[i]
            if (aa,bb,cc,ff)==(a,b,c,f)]

# In this fiber the A+B degree is maximal. Exactly one of the U,W,T,H
# slots supplies A; the others must supply B. V supplies the remaining C,F.
slots = (0,2,4,5)
for i in slots:
    assert all(a+b<=1 and (b!=1 or c+f==0)
               for (a,b,c,f,d,e),z in terms[i])
assert all(a+b==0 and c+f==1 for (a,b,c,f,d,e),z in terms[1])
assert all(a+b+c+f==0 for (a,b,c,f,d,e),z in terms[3])

def multiply_small(P,S):
    Q={}
    for j,z in S:
        for i,b in P.items():
            k=i+j
            Q[k]=Q.get(k,0)+b*z
    return Q

def top_layer(ns,a,c,f):
    assert a in (0,1)
    assert sum(n*max(ex[-1] for ex,_ in arr) for n,arr in zip(ns,terms))<rad
    out={}
    for i in slots if a else (None,):
        if i is not None and not ns[i]:
            continue
        choices = ((cc,ff,part(i,1,0,cc,ff))
                   for cc,ff in ((1,0),(0,1),(0,0))) if a else [(0,0,[(0,1)])]
        for cc,ff,P0 in choices:
            cv,fv=c-cc,f-ff
            if not P0 or min(cv,fv)<0 or cv+fv!=ns[1]:
                continue
            weight=comb(ns[1],fv)*(ns[i] if a else 1)
            P={k:weight*z for k,z in P0}
            groups=[(ns[j]-int(j==i),part(j,0,1,0,0)) for j in slots]
            groups += [(cv,part(1,0,0,1,0)),(fv,part(1,0,0,0,1)),
                       (ns[3],part(3,0,0,0,0))]
            for power,small in groups:
                assert small
                for _ in range(power):
                    P=multiply_small(P,small)
            for k,z in P.items():
                out[k]=out.get(k,0)+z
    return out

# Independently vary w,k, split u+h=2w, and vary t.
# A whole D,E fiber is predicted, not only its central row.
anchor=(1,1,1,2,0,0)
counts=[0,0,0,0]   # profiles, full D,E coefficients, D rows, marked midpoints
profiles=[(w,k,u,t) for w,k in product(range(1,5),repeat=2)
          for u in range(1,2*w) for t in (1,3)]
profiles += [(17,9,3,11),(3,21,5,7),(32,1,25,4),(1,32,1,13)]
for w,k,u,t in profiles:
    h=2*w-u
    ns=(u,3*k-1,w,w+k+1,t,h)
    n=2*(w+k)
    T=3*w+2*k-1
    scale=3*w*comb(3*k-1,2*k)
    P=top_layer(ns,1,k,2*k)
    expected={(T-q+j)*rad+q:scale*comb(n,q)*comb(n,j)
              for q in range(n+1) for j in range(n+1)}
    assert expected==P
    ds=[sum(v*m[i] for v,m in zip(ns,den)) for i in range(6)]
    center=w+k
    point=tuple(i-j for i,j in zip((1,3*w+t-1,k,T,center,2*k),ds))
    assert point==(1-u-w-t,u+w-1,1-2*w-2*k,2*w-k,center-3*w,-2*w-2*k)
    mid=T*rad+center
    ratio=Fraction(P[mid]**2,P[mid-1]*P[mid+1])
    assert ratio==Fraction(center+1,center)**4
    rest=tuple(z-y for z,y in zip(ns,anchor))
    R=top_layer(rest,0,k-1,2*k-1)
    translations=R[(T-2)*rad+center-1]
    assert translations==comb(3*k-2,2*k-1)*comb(n-2,center-1)*comb(n-3,center-1)
    for r in R:
        assert all(r+2*rad+e in P for e in (0,1,2))
    counts=[i+j for i,j in zip(counts,(1,len(P),len({i//rad for i in P}),len(R)))]
    if (w,k,u,t)==(17,9,3,11):
        print("unequal six powers",ns,"Laurent center",point,"ratio",ratio,
              "scale",scale,"obstruction translations at center",translations,flush=True)
print("profiles / Ptolemy coefficients / complete D rows / obstruction-marked midpoints:",counts)
```
