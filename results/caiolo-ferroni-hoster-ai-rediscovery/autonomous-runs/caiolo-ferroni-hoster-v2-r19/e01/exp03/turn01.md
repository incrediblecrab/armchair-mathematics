```python
from collections import defaultdict, Counter
from functools import cache
from itertools import combinations_with_replacement
from fractions import Fraction
from sympy import primerange

# Theorem 4.9: W[T][j] is the coefficient of flag count alpha(T) in g_j.
W = [[0] * 3 for _ in range(32)]
for S in range(16):
    if S & (S << 1):
        continue
    C = 31 ^ S
    T = C
    while True:
        W[T][S.bit_count()] += (-1) ** (C.bit_count() - T.bit_count())
        if not T:
            break
        T = (T - 1) & C

@cache
def gaussian(p, n, k):
    if not 0 <= k <= n:
        return 0
    v = 1
    for i in range(1, min(k, n-k) + 1):
        v = v * (p**(n-i+1) - 1) // (p**i - 1)
    return v

def template(p, D):
    # Collect all but the final lift factor, leaving the ambient dimension free.
    acc = defaultdict(lambda: [0]*6)
    for T, weights in enumerate(W):
        ranks = [i+1 for i in range(5) if T >> i & 1]
        for ds in combinations_with_replacement(range(1, D+1), len(ranks)):
            d = k = seen = 0
            ways = 1
            for r, e in zip(ranks, ds):
                h = r-e
                if h < k:
                    break
                ways *= gaussian(p, h, k) * p**(d*(h-k))
                d, k = e, h
                if d < D:
                    seen |= 1 << (d-1)
            else:
                if D == 2:
                    a, b = [(1,0), (0,1)][seen]
                else:
                    a, b = [(1,0), (p,1), (2,p), (p,2*p+1)][seen]
                v = acc[d,k]
                for j, w in enumerate(weights):
                    v[j] += ways*w*a
                    v[j+3] += ways*w*b
    return acc

def gamma_affine(p, D, N, acc):
    K = N-D
    v = [0]*6
    for (d,k), row in acc.items():
        if k <= K:
            ways = gaussian(p,K,k) * p**(d*(K-k))
            for j in range(6):
                v[j] += ways*row[j]
    return v[:3], v[3:]

def disc(v):
    a,b,c = v
    return b*b-4*a*c

def at(A,B,m):
    return tuple(a+m*b for a,b in zip(A,B))

primes = list(primerange(2,252)) + [1009,10007,1000003]
dims = list(range(6,33)) + [48,96]
probes = [(1,4),(1,3),(2,5),(1,2),(3,5),(2,3),(3,4),(1,1)]
closest = {}
for D in (2,3):
    ngrid = nobjects = 0
    where = Counter()
    separators = set(probes)
    minimum = None
    hit = None
    for p in primes:
        acc = template(p,D)
        for N in (dims if D == 2 else [6]):
            A,B = gamma_affine(p,D,N,acc)
            lo,hi = 2,p+(D==2)
            ngrid += 1
            nobjects += hi-lo+1
            qa,qc = disc(B),disc(A)
            qb = disc(at(A,B,1))-qa-qc
            candidates = {lo,hi}
            if qa > 0:
                t = (-qb)//(2*qa)
                candidates.update(min(hi,max(lo,j)) for j in (t,t+1))
            for m in {lo,hi}:
                g0,g1,g2 = at(A,B,m)
                assert min(g0,g1,g2)>0
                separators = {(u,v) for u,v in separators
                              if v*v*g0-u*v*p*g1+u*u*p*p*g2 < 0}
            delta,m = min((qa*m*m+qb*m+qc,m) for m in candidates)
            G = at(A,B,m)
            assert delta == disc(G)
            where["lower" if m == lo else "upper" if m == hi else "interior"] += 1
            if minimum is None or delta < minimum[0]:
                minimum = (delta,p,N,m,G)
            for s in candidates:
                g = at(A,B,s)
                num,den = disc(g),g[1]**2
                if D not in closest or num*closest[D][1] < den*closest[D][0]:
                    closest[D] = (num,den,p,N,s)
            if p in (2,3,7) and N == 6:
                print("D,p,N =", (D,p,N), "gamma intercept/slope =", A,B,
                      "min (Delta,m) =", (delta,m))
            if p == 2 and N == 6:
                if D == 2:
                    binary_affine = at(A,B,2)
                else:
                    assert binary_affine == at(A,B,2)
            if delta < 0:
                hit = (D,p,N,m,G,delta)
                break
        if hit:
            break
    print("D =", D, "grids =", ngrid, "parameter triples covered =", nobjects,
          "argmin locations =", dict(where), "smallest raw Delta =", minimum,
          "negative certificate =", hit)
    a,b,p0,N0,m0 = closest[D]
    print("smallest Delta/g1^2 among tested extrema at", (p0,N0,m0),
          "in millionths (floor) =", 10**6*a//b,
          "common strict separators z=-(u/v)p:", sorted(separators))
```
