```python
from fractions import Fraction
from functools import cache
from math import comb

@cache
def euler(j):
    if j <= 1:
        return (1,)
    p = euler(j-1)
    return tuple(((k+1)*p[k] if k < len(p) else 0) +
                 ((j-k)*p[k-1] if k else 0) for k in range(j))

@cache
def V(r, s):
    H = [comb(s-1,r-1)] + [0]*(r-1)
    for j in range(r-1):
        w = comb(s,j)*comb(s-j-1,r-j-1)
        for k,a in enumerate(euler(j)):
            for i in range(1,r-j):
                H[k+i] += w*a
    g = []
    for i in range((r-1)//2+1):
        g.append(H[i]-sum(a*comb(r-1-2*j,i-j) for j,a in enumerate(g)))
    return tuple(g)

def subtract(a,b):
    return tuple(x-y for x,y in zip(a,b))

def Q(r,s,u):
    # Summing in s=h+1,...,n gives r*G at m=0 or at the packing bound.
    v = subtract(V(r,s),V(r,s-1))
    w = u*comb(s-1,r-2)
    return tuple(r*a-w*b for a,b in zip(v,V(r,r)))

def value(g,z):
    # denominator-cleared G(-z)
    p,q = z.numerator,z.denominator
    return sum(a*(-p)**i*q**(len(g)-1-i) for i,a in enumerate(g))

for r in range(5,9):
    # Q(r,r+1+z,u) has degree <= r-2 in z by Proposition 6.9.
    # Its coefficients in the binomial(z,k) basis are forward differences.
    rows = []
    for u in (0,1):
        tab = [Q(r,s,u) for s in range(r+1,2*r+1)]
        for k in range(r-1):
            rows.append(tab[0])
            tab = [subtract(b,a) for a,b in zip(tab,tab[1:])]
        assert not any(tab[0])
    d = (r-1)//2
    print("rank",r,"Newton rows",len(rows),"min constant and leading",
          min(g[0] for g in rows),min(g[-1] for g in rows))
    grid = sorted({Fraction(p,q) for p in range(1,81) for q in range(1,81)})
    choices = [[z for z in grid if all((-1)**i*value(g,z)>0 for g in rows)]
               for i in range(1,d)]
    if d == 2:
        chains = [(a,) for a in choices[0]]
    else:
        chains = [(a,b) for a in choices[0] for b in choices[1] if a<b]
    if not chains:
        print("No joint separators found; all certified grid results still stand.")
        continue
    cuts = min(chains,key=lambda c: (sum(z.numerator+z.denominator for z in c),c))
    print("separators",tuple(str(-z) for z in cuts),
          "minimum signed cleared evaluations",
          tuple(min((-1)**i*value(g,z) for g in rows) for i,z in enumerate(cuts,1)))
```
