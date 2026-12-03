```python
from collections import Counter
from functools import lru_cache
from math import comb
import json
import numpy as np

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def parts(n, cap):
    if not n:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for tail in parts(n-k, k):
            yield (k,) + tail

def arms(pairs, cap):
    if not pairs:
        yield ()
    for k in range(cap, 1, -1):
        d = C(k, 2)
        if d <= pairs:
            for tail in arms(pairs-d, k):
                yield (k,) + tail

def signatures(n, witnesses):
    for par in parts(n, n):
        budget = C(n, 2) - sum(C(k, 2) for k in par)
        for fin in arms(budget, len(par)):
            if len(fin) < witnesses:
                continue
            if len(par) >= 2 and len(fin) < par[0]*par[1]:
                continue
            if len(fin) >= 2 and fin[0]+fin[1] > n+1:
                continue
            # A pencil of k wires meets any other pencil in at most one wire.
            pencils = par + fin
            if any(sum(C(max(0, s-1), 2) for j,s in enumerate(pencils) if j != i)
                   > C(n-k, 2) for i,k in enumerate(pencils)):
                continue
            yield par, fin

def mel(k):
    return 3-k if k >= 2 else 0

@lru_cache(None)
def contribution(a,b,r,s,i,j,extra):
    # Sum of 3-m over all restrictions choosing i red and j blue,
    # for one flat with r red, s blue and 'extra' compulsory points.
    return sum(C(r,u)*C(a-r,i-u)*C(s,v)*C(b-s,j-v)*mel(u+v+extra)
               for u in range(min(i,r)+1) for v in range(min(j,s)+1))

def screen(a,b):
    R = list(signatures(a,b))
    B = list(signatures(b,a))
    tests = [(i,j,p) for i in range(1,a+1) for j in range(1,b+1)
             for p in (0,1) if p or min(i,j)>=2]
    def features(sig, red):
        par,fin = sig
        def f(k,l,i,j,e):
            return contribution(a,b,k if red else l,l if red else k,i,j,e)
        return [sum(count*f(k,0,i,j,p) for k,count in Counter(par).items())
                + sum(count*(f(k,1,i,j,0)-k*f(1,1,i,j,0))
                      for k,count in Counter(fin).items()) for i,j,p in tests]
    rvec = np.array([features(sig,True) for sig in R], dtype=np.int64)
    bvec = np.array([features(sig,False) for sig in B], dtype=np.int64)
    target = np.array([3*C(a,i)*C(b,j)-a*b*contribution(a,b,1,1,i,j,0)
                       for i,j,p in tests], dtype=np.int64)
    good = []
    for ri,(par,fin) in enumerate(R):
        for bi in np.flatnonzero(np.all(bvec >= target-rvec[ri], axis=1)):
            q,g = B[bi]
            if sum(fin)+sum(g) <= a*b:
                good.append((par,fin,q,g))
    print("type", (a,b), "individual signatures", (len(R),len(B)),
          "joint signatures passing all averaged rank-three restrictions", len(good))
    print("survivors by largest red/blue parallel class:",
          sorted(Counter((s[0][0],s[2][0]) for s in good).items()))
    print("survivors by number of red/blue parallel classes:",
          sorted(Counter((len(s[0]),len(s[2])) for s in good).items()))
    return good

spectra = {f"{a},{b}":screen(a,b) for a,b in [(7,10),(8,9)]}
with open("wire18_spectra.json","w") as f:
    json.dump(spectra,f,separators=(",",":"))
```
