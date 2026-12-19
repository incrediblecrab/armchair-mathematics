```python
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from fractions import Fraction
import numpy as np
from sympy import nextprime

# Write N=2h, d=h-s-r for offsets r in {0,m,g}. Binary-face
# triples with disjoint blocks have even offsets, hence positive relative
# weights. Joint zeros require E[z]=N, Var(z)=2N(N-1), z=4(s+r)^2.
# For support in [a,b], Var(z)/E[z]^2 <= (b-a)^2/(4ab).
# If s >= g/2 then b/a <= 9, so this is <= 16/9, impossible for N>=12.
# Thus testing s<g/2 and 2s^2<h<2(s+g)^2 covers ALL dimensions.
patterns = set()
for p,q in combinations(range(1,11),2):  # binary gaps 2 through 1024
    A,B = 1<<p, 1<<q
    for a,b,c in combinations((0,A,B,A+B),3):
        patterns.add((b-a,c-a))

class Field:
    def __init__(self,p):
        self.p = p
        f = [1]*p
        inv = [1]*p
        for i in range(1,p):
            f[i] = f[i-1]*i % p
        inv[-1] = pow(f[-1],-1,p)
        for i in range(p-1,0,-1):
            inv[i-1] = inv[i]*i % p
        self.f = np.array(f,dtype=np.int64)
        self.inv = np.array(inv,dtype=np.int64)
        self.h = np.arange(p,dtype=np.int64)
        self.H = 4*self.h*(2*self.h-1) % p
        self.tabs = {}
    def rising(self,k):
        # tab[t] = (t+1)...(t+k) mod p, including all denominator poles.
        if k not in self.tabs:
            p = self.p
            a = np.zeros(p,dtype=np.int64)
            a[:p-k] = self.f[k:]*self.inv[:p-k] % p
            self.tabs[k] = np.tile(a,2)
        return self.tabs[k]
    def shifted(self,k,start):
        i = start % self.p
        return self.rising(k)[i:i+self.p]
    def roots(self,s,m,g):
        p,h = self.p,self.h
        w0 = self.shifted(g,s)
        wm = self.shifted(m,-s-m)*self.shifted(g-m,s+m) % p
        wg = self.shifted(g,-s-g)
        x,y,z = ((4*(s+r)**2 % p)-2*h for r in (0,m,g))
        ix = np.flatnonzero((w0*x + wm*y + wg*z) % p == 0)
        H = self.H[ix]
        v = (w0[ix]*(x[ix]**2-H) + wm[ix]*(y[ix]**2-H)
             + wg[ix]*(z[ix]**2-H))
        return ix[v % p == 0].tolist()

def exact(h,s,m,g):
    # The three integer weights are proportional to C(2h,h-s-r).
    u = comb(g,m)
    w = (u*comb(h+s+g,g), comb(h-s,m)*comb(h+s+g,g-m), u*comb(h-s,g))
    N = 2*h
    zs = [4*(s+r)**2 for r in (0,m,g)]
    return (sum(v*(z-N) for v,z in zip(w,zs)),
            sum(v*(z*z-3*(N-1)*z-N) for v,z in zip(w,zs)))

def raw_ratios(h,s,m,g):
    n = 2*h-1
    ds = tuple(sorted(h-s-r for r in (0,m,g)))
    left = sorted(k for d in ds for k in (d-1,d))
    k0 = left[0]
    # Raw moments divided by the common nonzero C(n,k0).
    terms = []
    for k in left:
        v = (-1)**k*Fraction(comb(n-k0,k-k0),comb(k,k-k0))
        terms.extend(((k,v),(n-k,-v)))
    return ds,[sum(v*k**j for k,v in terms) for j in range(5)]

by_g = defaultdict(list)
for m,g in patterns:
    by_g[g].append(m)

stats = Counter()
hits, controls = [], []
for g, mids in sorted(by_g.items()):
    p = int(nextprime(3*g+17))
    q = int(nextprime(p))
    fp,fq = Field(p),Field(q)
    ip = pow(p,-1,q)
    for s in range(1,(g+1)//2):
        lo = max(6,s+g+1,2*s*s+1)
        hi = 2*(s+g)**2-1
        assert hi < p*q
        for m in mids:
            stats["(s,m,g) slices"] += 1
            stats["admissible integer h before sieve"] += hi-lo+1
            rp = fp.roots(s,m,g)
            if not rp:
                continue
            stats["slices surviving first prime"] += 1
            rq = fq.roots(s,m,g)
            if not rq:
                continue
            stats["slices surviving both primes"] += 1
            for a in rp:
                for b in rq:
                    h = a+p*((b-a)*ip % q)
                    if lo <= h <= hi:
                        stats["CRT survivors in range"] += 1
                        if exact(h,s,m,g) != (0,0):
                            continue
                        ds,cert = raw_ratios(h,s,m,g)
                        assert cert == [0]*5
                        item = (2*h-1,ds,list(map(int,cert)))
                        (controls if 2*h == 12 else hits).append(item)
                        if 2*h > 12:
                            print("COUNTEREXAMPLE:",item,flush=True)
assert controls == [(11,(1,3,5),[0]*5)]
print("Distinct normalized binary-face triples:",len(patterns))
print("All dimensions covered for each pattern; maximal span:",max(by_g))
print(dict(stats))
print("Constant positive controls:",controls)
print("Certified nonconstant profiles:",hits)
```
