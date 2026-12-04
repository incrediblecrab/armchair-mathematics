```python
from itertools import permutations
from fractions import Fraction
from math import prod
import sympy as sp

# Seed order: a=02, b=24, c=04, d=46, e=68, f=48.
X = a, b, c, d, e, f = sp.symbols("a b c d e f")

# Boundary edges are 1. Ptolemy gives, in order:
# f*p06=c*e+d, d*p05=c+p06, c*p25=a+b*p05,
# a*p15=p25+p05, b*p35=1+p25, d*p58=e+f,
# e*p57=1+p58, e*p07=1+p06.
p06 = (c*e + d)/f
p05 = (c + p06)/d
p25 = (a + b*p05)/c
p58 = (e + f)/d
factors = [(p25 + p05)/a, (1 + p25)/b, (1 + p58)/e, (1 + p06)/e]

# Six base-64 digits encode a numerator exponent; bounds checked below
# ensure that adding two p04 steps cannot carry into another coordinate.
def pack(u):
    return sum(int(v) << (6*t) for t, v in enumerate(u))

def unpack(s):
    return tuple((s >> (6*t)) & 63 for t in range(6))

terms, denoms, bounds, masses = [], [], [], []
for name, expr in zip(("15", "35", "57", "07"), factors):
    num, den = sp.fraction(sp.cancel(expr))
    ts = sp.Poly(num, *X).terms()
    [(v, coef)] = sp.Poly(den, *X).terms()
    assert coef == 1 and all(k > 0 for u, k in ts)
    terms.append([(pack(u), int(k)) for u, k in ts])
    denoms.append(v)
    bounds.append(tuple(max(u[t] for u, k in ts) for t in range(6)))
    masses.append(sum(int(k) for u, k in ts))
    print(f"p{name} = ({num})/({den})")

step = 1 << 12  # c is digit 2, starting from 0
def test(exps):
    assert all(sum(m*v[t] for m, v in zip(exps, bounds)) + 2 < 64
               for t in range(6))
    shift = tuple(sum(m*v[t] for m, v in zip(exps, denoms)) for t in range(6))
    P = {0: 1}
    for ts, m in zip(terms, exps):
        for _ in range(m):
            Q = {}
            for h, coef in P.items():
                for delta, mult in ts:
                    z = h + delta
                    Q[z] = Q.get(z, 0) + coef*mult
            P = Q
    assert sum(P.values()) == prod(s**m for s, m in zip(masses, exps))

    pairs = holes = failures = 0
    best = None
    for h, L in P.items():
        R = P.get(h + 2*step, 0)
        if not R:
            continue
        M = P.get(h + step, 0)
        pairs += 1
        holes += (M == 0)
        n, d = M*M, L*R
        failures += (n < d)
        if best is None or n*best[1] < best[0]*d:
            center = tuple(v-w for v, w in zip(unpack(h+step), shift))
            best = (n, d, center, (L, M, R))
    row = None if best is None else (Fraction(*best[:2]), best[2], best[3])
    return len(P), pairs, holes, failures, row

total = [0, 0, 0]
overall = None
patterns = list(permutations((1, 2, 3, 4))) + [(2,)*4, (4,)*4]
for exps in patterns:
    support, pairs, holes, failures, row = test(exps)
    total = [x+y for x, y in zip(total, (pairs, holes, failures))]
    print(exps, "support/pairs/holes/failures:", support, pairs, holes, failures,
          "min, Laurent center, (L,M,R):", row, flush=True)
    if row is not None and (overall is None or row[0] < overall[0]):
        overall = row[0], exps, row[1], row[2]
print("TOTAL pairs/holes/failures:", *total)
print("GLOBAL minimum, powers, Laurent center, coefficients:", overall)
```
