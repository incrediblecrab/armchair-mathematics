```python
from functools import cache
from math import gcd, isqrt
from collections import Counter
import sympy as sp

# Remove the radius cutoff. Allow all endpoint and middle widths even for
# sparse interfaces: a lower bound for this relaxation covers the requested class.
W, S = 12, 1 << 100
widths = range(1, W + 1)
ks = {a: tuple(k for k in range(a) if a*k % 2 == 0) for a in widths}
opts = {a: [(b, q, a*b*q//g, q < g)
            for b in widths for g in (gcd(a, b),) for q in range(1, g+1)]
        for a in widths}

@cache
def edge(m, d, e):
    return isqrt((S*m)**2 // (d*e))

@cache
def extensions(a, incoming):
    return [(b, m//b, d, int(a > 1) | (2*thin),
             S*a*k//(2*d) - S//2, (a, k, q))
            for b, q, m, thin in opts[a] for k in ks[a]
            for d in (incoming + k + m//a,)]

# A state has a pending next bag of width b, incoming count t per vertex
# there, previous degree d, and flags for enlarged interior / thin interface.
# Cost subtracts 1/2 per processed bag and excludes the pending interface.
dist = {}
for a in widths:
    for b, q, m, thin in opts[a]:
        for k in ks[a]:
            d = k + m//a
            key = b, m//b, d, 2*thin
            cost = S*a*k//(2*d) - S//2
            if key not in dist or cost < dist[key][0]:
                dist[key] = cost, ((a, k, q),)

front = dist.copy()
for iteration in range(1, 101):
    new = {}
    for (a, t, e, flags), (cost, path) in front.items():
        incoming_m = a*t
        for b, u, d, f, local, step in extensions(a, t):
            z = cost + local + edge(incoming_m, e, d)
            key = b, u, d, flags | f
            old = dist.get(key)
            if old is None or z < old[0]:
                rec = z, path + (step,)
                dist[key] = new[key] = rec
    if not new:
        print("Bellman fixed point:", iteration, "rounds;", len(dist), "states", flush=True)
        break
    front = new
else:
    raise RuntimeError("no fixed point; no all-length claim")

best = {}
for (a, t, e, flags), (cost, path) in dist.items():
    if not flags & 1:
        continue
    for k in ks[a]:
        d = t + k
        z = cost + edge(a*t, e, d) + S*a*k//(2*d) - S//2
        if flags not in best or z < best[flags][0]:
            best[flags] = z, path + ((a, k, 0),)

for flags, (z, path) in sorted(best.items()):
    A, K, Q = zip(*path)
    M = [a*b*q//gcd(a,b) for a,b,q in zip(A,A[1:],Q)]
    D = [k + (l+m)//a for a,k,l,m in zip(A,K,[0]+M,M+[0])]
    hist = Counter()
    for a,k,d in zip(A,K,D):
        if k:
            hist[d*d] += a*k//2
    for m,d,e in zip(M,D,D[1:]):
        hist[d*e] += m
    gap = sp.simplify(sum(m/sp.sqrt(p) for p,m in hist.items())
                      - sp.Rational(len(A),2))
    print("complete" if flags == 1 else "at least one thin interface")
    print("ALL LENGTHS, widths <= 12: exact lower bound on R - (#bags)/2:",
          z, "/ 2^100", "(approximately", z/S, ")")
    print("witness widths", A, "k", K, "q", Q[:-1])
    print("degree products", dict(sorted(hist.items())), "witness gap", gap, flush=True)
```
