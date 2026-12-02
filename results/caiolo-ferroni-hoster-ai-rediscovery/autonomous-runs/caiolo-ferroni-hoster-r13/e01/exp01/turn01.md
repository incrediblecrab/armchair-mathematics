```python
from functools import cache
from sympy.polys.rings import ring
from sympy import ZZ

A, u, v = ring("u,v", ZZ)
q = 2 + u

@cache
def gaussian(a, c):
    if c < 0 or c > a:
        return A.zero
    if c == 0:
        return A.one
    return gaussian(a-1, c-1) + q**c * gaussian(a-1, c)

def gamma(r, m):
    @cache
    def flags(a, b, T):
        if not T:
            return A.one
        k = T.bit_length()
        rest = T ^ (1 << (k-1))
        total = A.zero
        for e in range(1, b+1):
            c = k-e
            if 0 <= c <= a:
                n = gaussian(a,c) * q**((a-c)*e)
                if (b,e) == (2,1):
                    n *= m
                total += n * flags(c,e,rest)
        return total

    R = (1 << (r-1))-1
    h = [flags(r-2,2,T) for T in range(R+1)]
    for i in range(r-1):
        for T in range(R+1):
            if T & (1 << i):
                h[T] = h[T] - h[T ^ (1 << i)]
    g = [A.zero for _ in range((r-1)//2+1)]
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            g[S.bit_count()] += h[R ^ S]
    return g

def disc(g):
    a,b,c = g[:3]
    if len(g) == 3:
        return b*b - 4*a*c
    d = g[3]
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def ev(p, U, V):
    return sum(int(c)*U**i*V**j for (i,j),c in p.items())

for r in (6,7):
    g2, g3 = gamma(r,2), gamma(r,3)
    slope = [b-a for a,b in zip(g2,g3)]
    for m in (2,3):
        g = [a+(m-2)*s for a,s in zip(g2,slope)]
        print("r,q,m =",r,2,m,"gamma =",[ev(p,0,0) for p in g],
              "discriminant =",ev(disc(g),0,0))
    for mode in ("m=2+v", "m=(2+(q+1)v)/(1+v)"):
        if mode == "m=2+v":
            g = [a+v*s for a,s in zip(g2,slope)]
        else:
            # Coefficients of (1+v)G, including both endpoints via v=0,infinity.
            g = [a+v*(a+(q-1)*s) for a,s in zip(g2,slope)]
        D = disc(g)
        print("r =",r,mode,"gamma coefficient minima =",
              [min(p.values()) for p in g])
        for j in range(2*(len(g)-2)+1):
            col = {i:int(c) for (i,k),c in D.items() if k==j}
            if col:
                print("v degree",j,"u degrees",(min(col),max(col)),
                      "negative coefficients",sum(c<0 for c in col.values()),
                      "u^0 coefficient",col.get(0,0))
```
