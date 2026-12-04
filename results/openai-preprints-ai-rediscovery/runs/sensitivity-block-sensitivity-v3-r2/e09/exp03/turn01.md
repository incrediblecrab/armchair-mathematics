```python
from itertools import permutations
from collections import Counter
from fractions import Fraction
from functools import reduce
from math import lcm
import numpy as np
from scipy.optimize import linprog
import sympy as sp

n = 4
N = 1 << n
full = (1 << N) - 1
vertices = range(N)
bits = [1 << i for i in range(n)]
neighbors = [[x ^ b for b in bits] for x in vertices]
group = []
for p in permutations(range(n)):
    perm = [sum(1 << p[i] for i in range(n) if x & (1 << i)) for x in vertices]
    group.extend(tuple(y ^ t for y in perm) for t in vertices)

def families(start, used, F):
    yield F
    for b in range(start, N):
        if not b & used:
            yield from families(b + 1, used | b, F + (b,))

packs = sorted(families(1, 0, ()), key=len, reverse=True)

def certificate(M, support, m):
    # Outside support, Mv >= mv is automatic by nonnegativity.
    K = M[np.ix_(support, support)]
    d = len(support)
    res = linprog(np.zeros(d), A_ub=m*np.eye(d)-K, b_ub=np.zeros(d),
                  A_eq=np.ones((1,d)), b_eq=[1], bounds=(0,None), method="highs")
    if not res.success:
        assert res.status == 2, res.message
        return None
    q = [Fraction(float(t)).limit_denominator(10**6) for t in res.x]
    den = reduce(lcm, (t.denominator for t in q), 1)
    w = [0]*len(M)
    for i, t in zip(support, q):
        w[i] = int(den*t)
    assert sum(w) == den and min(w) >= 0
    assert all(sum(int(a)*b for a,b in zip(row,w)) >= m*t for row,t in zip(M,w))
    return w

seen = set()
classes = Counter()
exceptional = []
checks = Counter()
for f in range(full + 1):
    if f in seen:
        continue
    ones = [x for x in vertices if f >> x & 1]
    orb = {sum(1 << g[x] for x in ones) for g in group}
    orb |= {full ^ h for h in orb}
    assert not (seen & orb)
    seen.update(orb)
    val = [(f >> x) & 1 for x in vertices]
    s = max(sum(val[y] != val[x] for y in neighbors[x]) for x in vertices)
    bs_at = []
    maxpacks = []
    for x in vertices:
        good = [F for F in packs if all(val[x ^ b] != val[x] for b in F)]
        bs_at.append(len(good[0]))
        maxpacks.append([F for F in good if len(F) == bs_at[-1]])
    m = max(bs_at)
    classes[s,m] += 1
    if m <= s:
        continue
    local_results = Counter()
    polys = set()
    for x in vertices:
        if bs_at[x] != m:
            continue
        rows = [y for y in vertices if val[y] == val[x]]
        cols = [y for y in vertices if val[y] != val[x]]
        A = np.array([[int(y in neighbors[z]) for z in cols] for y in rows], dtype=int)
        M = A @ A.T
        polys.add(str(sp.factor(sp.Matrix(M).charpoly().as_expr())))
        for F in maxpacks[x]:
            endpoints = [x ^ b for b in F]
            loc = [i for i,y in enumerate(rows) if any(y in neighbors[z] for z in endpoints)]
            w = certificate(M, loc, m)
            if w is not None:
                verdict = "endpoint-local"
            else:
                w = certificate(M, list(range(len(M))), m)
                if w is not None:
                    verdict = "unrestricted-only"
                else:
                    K = m*sp.eye(len(M)) - sp.Matrix(M)
                    u = K.inv()*sp.ones(len(M),1)
                    assert all(t > 0 for t in u) and all(t > 0 for t in K*u)
                    verdict = "strict rational obstruction " + str(list(u))
            local_results[verdict] += 1
            checks[verdict] += 1
    exceptional.append((hex(f), len(orb), s, m, dict(local_results), sorted(polys)))

assert len(seen) == 65536 and sum(classes.values()) == 222
print("NPN class counts (s,bs):", sorted(classes.items()))
print("exceptional (truth mask, orbit size, s, bs, all maximizing witness/packing checks, charpolys):")
for row in exceptional:
    print(row)
print("total exceptional checks on representatives:", dict(checks))
```
