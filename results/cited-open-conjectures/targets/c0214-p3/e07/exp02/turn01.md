```python
from itertools import product
from collections import defaultdict, Counter
from fractions import Fraction
from math import factorial, lcm
import numpy as np

cap = (16, 14, 12, 10, 8, 6, 4)
def diagrams(prefix=()):
    i = len(prefix)
    if i == len(cap):
        yield prefix
        return
    hi = min(cap[i], max(prefix[-1] - 1, 0)) if i else cap[0]
    for x in range(hi + 1):
        yield from diagrams(prefix + (x,))

states = list(diagrams())
idx = {a: i for i, a in enumerate(states)}
def pad(a):
    return a + (0,) * (len(cap) - len(a))

edges = defaultdict(list)
for dst, a in enumerate(states):
    for i, x in enumerate(a):
        if not x:
            break
        src = idx.get(a[:i] + (x - 1,) + a[i+1:])
        if src is not None:
            edges[i, x].append((dst, src))
sweeps = [np.array(edges[k], dtype=np.intp).T for k in sorted(edges)]

ends = [(p, e, tuple(2*(p-i)+1+b for i, b in enumerate(e)))
        for p in (6, 7) for e in product((0, 1), repeat=p)]
ei = np.array([idx[pad(a)] for _, _, a in ends])
D = max(sum(a) for _, _, a in ends) - 3
F = factorial(D)

# T[j][k] = F times the coefficient of t^k in binom(t,j).
fall, T = [1], []
for j in range(D + 1):
    T.append([v * (F // factorial(j)) for v in fall])
    fall = [x - j*y for x, y in zip([0] + fall, fall + [0])]

def expand(c):
    return [sum(c[j]*T[j][k] for j in range(k, len(c)))
            for k in range(len(c))]

stats = Counter()
best = None
negative = None
maxima_min = {}
for s in (2, 3, 4):
    mu = tuple(range(s, 0, -1))
    nu = (s + 1,) + mu[1:]
    f = np.zeros(len(states), dtype=object)
    f[idx[pad(nu)]] = 1
    layers = [f[ei].tolist()]
    for j in range(1, max(sum(a) for _, _, a in ends) - sum(nu) + 1):
        g = f.copy()
        # Each comparable pair has one route: extend rows top to bottom,
        # and extend each individual row in increasing length order.
        for dst, src in sweeps:
            g[dst] += g[src]
        f = g - f
        layers.append(f[ei].tolist())

    groups = defaultdict(list)
    for (p, e, a), col in zip(ends, zip(*layers)):
        d = sum(a) - sum(mu)
        r = list(col[:d])
        assert r[0] == 0 and r[1] == 1 and min(r[1:]) > 0 and not any(col[d:])
        # Summing binom(q,j) gives binom(t,j) + binom(t,j+1), j>=1.
        c = [x+y for x, y in zip(r+[0], [0]+r)]
        R, P = expand(r), expand(c)
        assert P[0] == R[0] == 0 and sum(P) == sum(R) == F
        signed = sum(Fraction((-1)**(j-1)*r[j], j*(j+1)) for j in range(1,d))
        assert signed == Fraction(P[1], F)
        for label, coeffs, chain, inner in (("original", P, c, mu), ("removed", R, r, nu)):
            for k, v in enumerate(coeffs[1:], 1):
                stats[label, (v > 0) - (v < 0)] += 1
                if v < 0 and negative is None:
                    negative = (label, a, inner, k, Fraction(v,F), chain, r)
        rec = (signed, a, mu, Fraction(R[1], F), d, r)
        if best is None or rec[:3] < best[:3]:
            best = rec
        groups[p].append((e, rec))
        m = 1 + sum(a[i] - a[i+1] > 1 for i in range(p-1))
        maxima_min[m] = min(signed, maxima_min.get(m, signed))

    for p, rows in groups.items():
        by_e = {e: rec[0] for e, rec in rows}
        changes = Counter()
        for e, v in by_e.items():
            for i, b in enumerate(e):
                if not b:
                    w = by_e[e[:i]+(1,)+e[i+1:]]
                    changes[(w > v)-(w < v)] += 1
        lo = min(rec for _, rec in rows)
        print("s,p", s, p, "n", len(rows), "min", str(lo[0]), "lambda", lo[1],
              "max", str(max(by_e.values())), "one-bit changes", dict(changes),
              "original slope below removed", sum(rec[0]<rec[3] for _, rec in rows))
print("nonconstant coefficient sign counts", dict(stats))
print("min original slope by number of maxima", {k:str(v) for k,v in sorted(maxima_min.items())})
v, a, mu, vr, d, r = best
H = lcm(*(j*(j+1) for j in range(1,d)))
print("global min", a, mu, "area", d, "original slope", str(v), "removed slope", str(vr))
print("signed sum numerator and common denominator", int(H*v), H)
print("C_1 through C_(d-1) of removed shape at global minimum", r[1:])
print("first negative certificate", negative)
```
