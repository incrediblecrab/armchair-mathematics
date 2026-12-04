```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import comb
from operator import add, sub

seed = ((0, 3), (3, 6), (0, 6), (0, 2), (3, 5), (6, 8))
factors = ((1, 5), (2, 4), (2, 5), (5, 7), (1, 7), (1, 8))

def crosses(e, f):
    a, b = e
    c, d = f
    return a < c < b < d or c < a < d < b

for triangulation in (seed, factors):
    assert all(not crosses(e, f) for e in triangulation for f in triangulation)

def center(N, tau, q):
    h = 5*N//2 + tau
    return (q+N-h, -3*N, h-11*N//2, -N//2, h-N, -2*N)

@cache
def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def extracted(N, tau):
    H, Q, delta, w, K = 2*N, 3*N//2, 3*N, -N, 2*N
    dg = {
        g: C(4*N, g) * sum(C(N, delta-g-i)*C(N, i)*C(K+i, N)
                            for i in range(N+1))
        for g in range(N, 3*N+1)
    }
    sm = [sum(v*C(w+g, H-m)*C(m+g, m+tau) for g, v in dg.items())
          for m in range(H+1)]
    eta = [C(Q, d)*sum(C(N, m-d)*sm[m] for m in range(d, min(H, d+N)+1))
           for d in range(Q+1)]
    return [C(N, N//2)*sum(v*C(H-d, q) for d, v in enumerate(eta))
            for q in range(H+1)]

# Independent Laurent multiplication using only boundary values and Ptolemy.
one = {(0,)*6: 1}
units = [tuple(int(i == j) for i in range(6)) for j in range(6)]

def mul(p, r):
    out = defaultdict(int)
    for u, a in p.items():
        for v, b in r.items():
            out[tuple(map(add, u, v))] += a*b
    return out

@cache
def diagonal(e):
    i, j = e
    if j == i+1 or e == (0, 8):
        return one
    if e in seed:
        return {units[seed.index(e)]: 1}
    for s, f in enumerate(seed):
        if crosses(e, f):
            k, l = f
            def arc(a, b):
                return diagonal((min(a, b), max(a, b)))
            terms = mul(arc(i, k), arc(j, l))
            for u, v in mul(arc(i, l), arc(j, k)).items():
                terms[u] += v
            return {tuple(map(sub, u, units[s])): v for u, v in terms.items()}
    raise AssertionError(e)

# P at N=2 is half_product squared. Extract each square coefficient by convolution.
half_product = one
for e, power in zip(factors, (1, 1, 1, 4, 1, 1)):
    for _ in range(power):
        half_product = mul(half_product, diagonal(e))

for tau in (-1, 1):
    direct = []
    for q in range(5):
        target = center(2, tau, q)
        direct.append(sum(v*half_product.get(tuple(map(sub, target, u)), 0)
                          for u, v in half_product.items()))
    formula = extracted(2, tau)
    print("N=2 tau=", tau, "direct:", direct, "extracted:", formula, flush=True)
    assert direct == formula, "Shifted extraction disagrees with Ptolemy"

counts = Counter()
best = {}
first_failure = None
scale = 10**9
print("N | tau<0: minimizing q, floor(10^9 M²/LR) | tau>0: same")
for N in range(2, 33, 2):
    line = []
    for sign in (-1, 1):
        tau = sign*(N//2)
        row = extracted(N, tau)
        local = []
        for q in range(1, 2*N):
            L, M, R = row[q-1:q+2]
            if not (L and R):
                counts["zero endpoint"] += 1
                continue
            det = M*M-L*R
            counts["strict" if det > 0 else "equal" if det == 0 else "negative"] += 1
            record = (Fraction(M*M, L*R), q, N, tau, (L, M, R))
            local.append(record)
            if det < 0 and first_failure is None:
                first_failure = (N, tau, q, center(N, tau, q), L, M, R, det)
        if local:
            r = min(local)
            if sign not in best or r < best[sign]:
                best[sign] = r
            line.append((r[1], (scale*r[0].numerator)//r[0].denominator))
        else:
            line.append(None)
    print(N, *line)

print("Counts:", dict(counts))
for sign, (ratio, q, N, tau, triple) in sorted(best.items()):
    print("Minimum for sign", sign, "N,tau,q:", (N, tau, q),
          "center:", center(N, tau, q), "exact ratio:", ratio, "triple:", triple)
print("First failure (N,tau,q,center,L,M,R,det):", first_failure)
```
