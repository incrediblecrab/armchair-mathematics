```python
from collections import Counter
from itertools import combinations
from functools import reduce
from operator import or_
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

def mask(xs):
    return sum(1 << x for x in set(xs))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def translates(B, n):
    return [mask((x+t) % n for x in B) for t in range(n)]

def histograms(A, V, q, requirements):
    n = len(A)
    active = mask(t for t in range(n) if not A[t] & ~V)
    allow = [mask(t for t in bits(active) if not (A[t] >> x) & 1)
             for x in range(n)]

    def hist(core):
        h = {active: 1}
        for x in bits(V & ~core):
            nxt = h.copy()
            for w, c in h.items():
                k = w & allow[x]
                nxt[k] = nxt.get(k, 0) + c
            h = nxt
        assert sum(h.values()) == 1 << (V & ~core).bit_count()
        return h

    P = hist(A[q])
    assert all(w & (1 << q) for w in P)
    O, previous = Counter(), []
    for req in requirements:
        core = reduce(or_, (A[t] for t in bits(req)), 0)
        assert not core & ~V
        for w, c in hist(core).items():
            assert w & req == req
            if not (w & (1 << q)) and not any(w & r == r for r in previous):
                O[w] += c
        previous.append(req)
    return P, O

def matching(P, O, q):
    total = sum(O.values())
    if P.get(1 << q, 0) >= total:
        # This one principal class conflicts with every outsider.
        return total, None

    ok = sorted(O)
    pk = sorted(P, key=P.get, reverse=True)
    p0 = 1 + len(ok)
    limit = min(32, len(pk))
    while True:
        # A saturating flow on a prefix certifies the full graph too.
        pp = np.asarray(pk[:limit], dtype=np.int64)
        sink = p0 + limit
        middle = [(p0 + np.flatnonzero((pp & w) == 0)).astype(np.int32)
                  for w in ok]
        sizes = [len(v) for v in middle]
        indices = np.concatenate([np.arange(1, p0, dtype=np.int32), *middle,
                                  np.full(limit, sink, dtype=np.int32)])
        indptr = np.cumsum([0, len(ok), *sizes, *([1] * limit), 0],
                           dtype=np.int32)
        capacities = np.concatenate([
            np.array([O[w] for w in ok], dtype=np.int32),
            np.full(sum(sizes), total + 1, dtype=np.int32),
            np.array([P[w] for w in pk[:limit]], dtype=np.int32)])
        g = csr_matrix((capacities, indices, indptr), shape=(sink+1, sink+1))
        flow = maximum_flow(g, 0, sink)
        nu = int(flow.flow_value)
        if nu == total:
            return nu, None
        if limit < len(pk):
            limit = min(4 * limit, len(pk))
            continue
        residual = g - flow.flow
        residual.eliminate_zeros()
        reached = set(breadth_first_order(residual, 0, directed=True,
                                          return_predecessors=False))
        keepO = [w for i, w in enumerate(ok, 1) if i in reached]
        keepP = [w for i, w in enumerate(pk, p0) if i not in reached]
        assert sum(O[w] for w in keepO) + sum(P[w] for w in keepP) == (
            sum(P.values()) + total - nu)
        return nu, keepO + keepP

best = None

def test(label, A, V, q, reqs):
    global best
    P, O = histograms(A, V, q, reqs)
    nu, selected = matching(P, O, q)
    p, o = sum(P.values()), sum(O.values())
    gain = o - nu
    if gain and (best is None or Fraction(gain, p) > best[0]):
        minimal = []
        for w in sorted(selected, key=lambda x: (x.bit_count(), x)):
            if not any(w & v == v for v in minimal):
                minimal.append(w)
        # For each pair, the least shared bit is a specific translate witness.
        assert all(u & v for i, u in enumerate(minimal) for v in minimal[i:])
        rebuilt = sum(c for H in (P, O) for w, c in H.items()
                      if any(w & u == u for u in minimal))
        assert rebuilt == p + gain
        lift = 1 << (len(A) - V.bit_count())
        best = (Fraction(gain, p), label, list(bits(A[0])), list(bits(V)), q,
                p, o, nu, rebuilt * lift, [hex(w) for w in minimal])
    return p, o, nu

for a in (2, 3, 4):
    B = {(i+12*j) % 29 for i in range(a) for j in range(a)}
    A = translates(B, 29)
    reqs = [mask(pair) for pair in combinations((0, 2, 24), 2)]
    rows = []
    for q in range(29):
        if (a, q) == (2, 13):
            continue
        V = A[q] | A[0] | A[2] | A[24]
        p, o, nu = test(("grid", a, q), A, V, q, reqs)
        rows.append((q, V.bit_count(), p, o, nu))
    print("grid a =", a, "(q, |V|, |P|, |O|, nu):", rows, flush=True)

R = (1, 5, 25)
orbits = sorted({tuple(sorted({(x*r) % 31 for r in R})) for x in range(1, 31)})
assert len(orbits) == 10 and all(len(z) == 3 for z in orbits)
triples = [tuple((j+2*r) % 31 for r in R) for j in R]
reqs = [mask(u+v) for t1, t2 in combinations(triples, 2)
        for u in combinations(t1, 2) for v in combinations(t2, 2)]
full = (1 << 31) - 1
rows = []
for four in combinations(orbits, 4):
    D = set().union(*four)
    B = set(range(31)) - D
    p, o, nu = test(("nested", sorted(D)), translates(B, 31), full, 0, reqs)
    assert p == 4096
    rows.append((o, nu, tuple(sorted(D))))
print("nested: instances, nonempty O, strict wins, sum |O|, sum nu:",
      len(rows), sum(o > 0 for o, _, _ in rows), sum(o > v for o, v, _ in rows),
      sum(o for o, _, _ in rows), sum(v for _, v, _ in rows))
print("nested min/max (|O|, nu, D):", min(rows), max(rows))
print("best strict-win certificate (relative gain, label, B, V, q, |P|, |O|, nu,"
      " lifted size, minimal witness masks; bit t means B+t):", best)
```
