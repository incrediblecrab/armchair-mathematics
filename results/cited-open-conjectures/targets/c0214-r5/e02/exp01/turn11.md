```python
from math import comb
from fractions import Fraction
from time import monotonic
import numpy as np
import sympy as sp

# Width n+1, outer tail [n] minus {4,2}, inner partition (4,2).
# The first n-4 diagonal updates are all (0,1), giving the vector
# (ys)^(n-4) * binom(n-4,j). Only four updates remain.
y = sp.Symbol("y")
s, d = 1-y, y*(1-y)
for n in range(6,41):
    h = n-4
    V = [comb(h,j) for j in range(h+1)]  # common initial factor d^h omitted
    for down in (True,False,True,False):
        if down:
            W = [s*V[0]] + [d*x for x in V[1:-1]] + [y*V[-1]]
            V = [a+b for a,b in zip(W,W[1:])]
        else:
            V = [d*(a+b) for a,b in zip([0]+V,V+[0])]
    remainder = d**2*(2+(2*n-8)*d+(2**n-8*n)*d**2)
    assert sp.Poly(sum(V)-remainder,y).is_zero
print("Four final diagonal steps: exact density formula verified symbolically for n=6..40",
      flush=True)

def predicted(n,a):
    # Integral of y^a times the proposed density:
    # [y(1-y)]^(n-2) * [2+(2n-8)y(1-y)+(2^n-8n)y^2(1-y)^2].
    def moment(k):
        return Fraction(1,(a+2*k+1)*comb(a+2*k,k))
    return 2*moment(n-2)+(2*n-8)*moment(n-1)+(2**n-8*n)*moment(n)

def literal(n,a):
    lam = (n+1+a,)+tuple(k for k in range(n,0,-1) if k not in (2,4))
    mu = (4,2)+(0,)*(len(lam)-2)
    N = sum(lam)-sum(mu)
    states = []
    def visit(p):
        r = len(p)
        if r==len(lam):
            states.append(p)
            return
        hi = min(lam[r],max(0,p[-1]-1)) if r else lam[r]
        for k in range(mu[r],hi+1):
            visit(p+(k,))
    visit(())
    ix = {p:i for i,p in enumerate(states)}
    E = {}
    for i,p in enumerate(states):
        for r,v in enumerate(p):
            if v<lam[r] and (not r or v+1<p[r-1]):
                src,dst = E.setdefault((r,v+1),([],[]))
                src.append(i)
                dst.append(ix[p[:r]+(v+1,)+p[r+1:]])
    ops = [(np.array(src),np.array(dst)) for _,(src,dst) in sorted(E.items())]
    v = np.zeros(len(states),dtype=object)
    v[ix[mu]] = 1
    counts = []
    for j in range(1,N+2):
        w = v.copy()
        for src,dst in ops:
            w[dst] += w[src]
        v = w-v
        counts.append(int(v[ix[lam]]))
    assert counts.pop()==0 and all(c>0 for c in counts)
    L = sum(Fraction(c if j%2 else -c,j) for j,c in enumerate(counts,1))
    assert L==predicted(n,a),(lam,a,L,predicted(n,a))
    print("n,a",n,a,"outer",lam,"inner (4,2)","cells",N,
          "ideals",len(states),"c2",counts[1],"linear",L,flush=True)

start = monotonic()
for n,a in ((6,0),(6,11),(8,7),(10,6),(12,4),(13,3),(14,2),(15,1)):
    literal(n,a)
print("independent strict-chain computations, seconds",round(monotonic()-start,1))
```
