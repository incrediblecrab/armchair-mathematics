```python
from math import gcd, isqrt, prod
from collections import Counter
from sympy import factorint

def hits(N, q, a):
    return [i for i in range(N)
            if (t := a + i*q) >= 0 and isqrt(t)**2 == t]

def search100(odd):
    N = 100
    D = prod(odd)
    q = 8*D
    H = isqrt(99*q//256)
    print("N,q,H,benchmark:", N, q, H, hits(N, 24, 1), flush=True)

    # Reorder the gap-lattice search: impose integrality of x first.
    # U*W = d*q/4, W=x+U. At every p|q, primitivity requires
    # the entire prime power of U*W to be on just one side.
    base = {p: 1 for p in (2, *odd)}
    sieves = []
    for p in (59,61,67,71,73,79,83,89,97,101):
        squares = {i*i % p for i in range(p)}
        sieves.append((p, [sum(1 << e for e in range(1,99)
                              if (r*r + e*q) % p in squares)
                           for r in range(p)]))

    pairs = trials = seeds = placements = 0
    starts = set()
    first_seed = None
    for d in range(1,99):
        M = d*q//4
        cap = min(H-1, isqrt(M-1))
        factors = base.copy()
        for p,k in factorint(d).items():
            factors[p] = factors.get(p,0) + k
        us = [1]
        for p,k in factors.items():
            powers = (p**k,) if p in base else tuple(p**j for j in range(1,k+1))
            us += [v*h for h in powers for v in us if v*h <= cap]
        for U in us:
            if U > cap:
                continue
            W = M//U
            x, y = W-U, W+U
            # e*q=4V(y+V), with 1 <= V <= H-U.
            lim = min(99-d, 4*(H-U)*(y+H-U)//q)
            if lim < 1:
                continue
            pairs += 1
            mask = (1 << (lim+1))-2
            for p,table in sieves:
                mask &= table[y % p]
                if not mask:
                    break
            while mask:
                bit = mask & -mask
                mask -= bit
                e = bit.bit_length()-1
                t = y*y + e*q
                z = isqrt(t)
                trials += 1
                if z*z != t:
                    continue
                V = (z-y)//2
                assert z == y+2*V and 0 < V <= H-U and gcd(x,q) == 1
                assert y*y-x*x == d*q and z*z-y*y == e*q
                assert all(U % p == 0 or V % p == 0 or (U+V) % p == 0 for p in odd)
                seeds += 1
                if first_seed is None:
                    first_seed = (x,U,V,d,e)
                placements += N-d-e
                starts.update(x*x-i*q for i in range(N-d-e))

    hist = Counter()
    best = None
    for a in sorted(starts):
        idx = hits(N,q,a)
        hist[len(idx)] += 1
        if best is None or len(idx) > len(best[1]):
            best = (a,idx)
    print("first pairs with nonempty index range, exact third-root tests, triples,"
          " placements with multiplicity, distinct placements:",
          pairs,trials,seeds,placements,len(starts))
    print("first (x,U,V,d,e), placement hit histogram, best (a,indices):",
          first_seed, sorted(hist.items()), best, flush=True)
    return hist

assert max(search100((3,))) == 16
search100((3,5,7,11,13,17,19,23,29,31,37,41,43,47,53))
```
