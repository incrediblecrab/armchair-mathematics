```python
import sympy as s
from functools import lru_cache
from math import comb
n,h,z=s.symbols('n h z')
def C(n,k):
    return s.prod(n-j for j in range(k))/s.factorial(k)
def gamP(r):
    # Formal paving matroid in which every hyperplane has size h.
    # An arbitrary paving matroid is a convex combination of these
    # flag-f vectors with weights binom(|H|,r-1)/binom(n,r-1).
    f=[]
    for S in range(1<<(r-1)):
        ranks=[i+1 for i in range(r-1) if S>>i&1]
        a=n;v=1
        if r-1 in ranks:a=h;v=C(n,r-1)/C(h,r-1);ranks.pop()
        for i in reversed(ranks):v*=C(a,i);a=i
        f.append(v)
    for i in range(r-1):
        for S in range(1<<(r-1)):
            if S>>i&1:f[S]-=f[S^(1<<i)]
    return [s.factor(sum(f[len(f)-1-t] for t in range(1<<(r-2)) if t.bit_count()==k and not t&(t>>1)))
            for k in range((r-1)//2+1)]
for r in (5,6):
    g=gamP(r)
    print("r=",r)
    for N in [r,r+5,2*r,100,10**5]:
        for H in set([r-1, min(r+1,N-1),N-1]):
            u=[a.subs({n:N,h:H}) for a in g]
            print(N,H,[float(v/u[0]) for v in u],s.polys.polytools.intervals(sum(v*z**i for i,v in enumerate(u)),eps=s.Rational(1,100)))
    # Gamma(-1/4) is linear in flags. Expand on the natural domain
    # n>=h+1>=r, to test for a common point of negative sign.
    a,b=s.symbols('a b')
    for K in [2,3,4,5,6,8,10]:
        val=s.factor(-sum(c*(-s.Rational(1,K))**i for i,c in enumerate(g)))
        numer,denom=s.fraction(val)
        coeffs=s.Poly(numer.subs({n:a+b+r,h:b+r-1}),a,b).coeffs()
        print("at -1/"+str(K), "coefficient range after shift:",min(coeffs),max(coeffs),"denominator:",denom)
```
