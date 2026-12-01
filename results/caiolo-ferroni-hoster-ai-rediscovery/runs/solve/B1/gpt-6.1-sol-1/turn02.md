```python
from functools import lru_cache
from math import comb
import sympy as sp
import numpy as np

x = sp.Symbol("x")

def arithmetic(q):
    @lru_cache(None)
    def gb(n,k):
        if k < 0 or k > n: return 0
        if k == 0 or k == n: return 1
        return gb(n-1,k-1)+q**k*gb(n-1,k)

    @lru_cache(None)
    def mu(d,n,r):
        if r == 0: return 1
        if r == d+n: return q**(d*(d-1)//2)
        return (-1)**(r+1)*sum(
            (-1)**(a+b)*gb(d,a)*comb(n,b)*q**(a*(a-1)//2)
            for a in range(min(d,r-1)+1)
            for b in range(min(n,r-1-a)+1))

    @lru_cache(None)
    def H(d,n,r):
        if r == 0: return (1,)
        out = [mu(d,n,r)]+[0]*(r-1)
        for a in range(min(d,r-2)+1):
            for b in range(min(n,r-2-a)+1):
                k=a+b
                factor=gb(d,a)*comb(n,b)*mu(d-a,n-b,r-k)
                lower=H(a,b,k)
                for i,v in enumerate(lower):
                    for j in range(1,r-k):
                        out[i+j] += factor*v
        assert out == out[::-1], (q,d,n,r)
        return tuple(out)
    return H,mu

def gamma(h):
    d=len(h)-1
    residual=list(h)
    g=[]
    for i in range(d//2+1):
        v=residual[i]
        g.append(v)
        for j in range(d-2*i+1):
            residual[i+j]-=v*comb(d-2*i,j)
    assert not any(residual)
    return g

H,mu=arithmetic(2)
print("Sanity U34",H(0,4,3))
print("Sanity Boolean4",H(0,4,4))

found=False
tested=0
for q in (2,3,5,7,11,17,31,81,257):
    H,mu=arithmetic(q)
    for a in range(1,6):
        for b in range(1,10):
            r=a+b
            if r < 5 or r > 13: continue
            for N in sorted({b,b+1,2*b,min(q**a,b*b),q**a//2,q**a}):
                if N < b or N > q**a or 2*a+N < r: continue
                c=q**(a*(a-1))*comb(N,b)
                h0=H(2*a,N,r)
                hb=H(a,b,r)
                h=tuple(u-c*v for u,v in zip(h0,hb))
                if h[0] <= 0 or min(h)<0: continue
                g=gamma(h)
                tested+=1
                scale=max(abs(v) for v in g)
                roots=np.polynomial.polynomial.polyroots(
                    [float(sp.Rational(v,scale)) for v in g])
                if any(abs(z.imag)>1e-6 for z in roots):
                    G=sp.Poly(sum(v*x**i for i,v in enumerate(g)),x)
                    real=G.count_roots(-sp.oo,sp.oo)
                    if real < G.degree():
                        print("COUNTEREXAMPLE PARAMETERS",q,a,b,N,
                              "rank",r,"blocks",c)
                        print("HSTAR COEFFICIENTS",h)
                        print("GAMMA",g)
                        print("EXACT REAL ROOT COUNT",real,
                              "DEGREE",G.degree())
                        print("DISCRIMINANT",sp.discriminant(G))
                        found=True
                        break
            if found: break
        if found: break
    print("q",q,"tested cumulative",tested,flush=True)
    if found: break
print("FOUND",found)
```
