```python
from itertools import product, permutations, combinations
from collections import Counter
from random import Random
import numpy as np

# F4 = F2[t]/(t^2+t+1); encode a+b*t by a+2*b.
def mul(x, y):
    z = (x if y & 1 else 0) ^ ((x << 1) if y & 2 else 0)
    return z ^ (7 if z & 4 else 0)

def norm(p):
    d = next(x for x in p if x)
    return tuple(mul(x, mul(d, d)) for x in p)

points = sorted({norm(p) for p in product(range(4), repeat=3) if any(p)})
pid = {p: i for i, p in enumerate(points)}
assert len(points) == 21
seed = tuple(sorted(pid[p] for p in
                    [(1, t, mul(t, t)) for t in range(4)] + [(0, 1, 0), (0, 0, 1)]))

# Elementary transvections generate SL(3,4); their projective images generate PSL.
gens = []
for i, j in permutations(range(3), 2):
    for a in (1, 2, 3):
        g = []
        for p in points:
            q = list(p)
            q[i] ^= mul(a, q[j])
            g.append(pid[norm(q)])
        assert sorted(g) == list(range(21))
        gens.append(g)

orbit, todo = {seed}, [seed]
while todo:
    h = todo.pop()
    for g in gens:
        h1 = tuple(sorted(g[p] for p in h))
        if h1 not in orbit:
            orbit.add(h1)
            todo.append(h1)
V = sorted(orbit)
H = list(map(set, V))
n = len(V)
assert n == 56
G = np.array([[int(h.isdisjoint(k)) for k in H] for h in H], dtype=np.int64)
I = np.eye(n, dtype=np.int64)
J = np.ones_like(I)
assert np.all(G.sum(axis=1) == 10) and np.array_equal(G @ G.T, 8*I - 2*G + 2*J)
B = I + G
assert np.array_equal(B @ B.T, 9*I + 2*J)
pairs = list(combinations(range(n), 2))
edges = [p for p in pairs if G[p]]
eid = {e: k for k, e in enumerate(edges)}
neighbors = [{j for j in range(n) if G[i, j]} for i in range(n)]
print("vertices, edges, SRG parameters:", n, len(edges), (56, 10, 0, 2))
print("closed-neighborhood Gram: 9I+2J")

# Diagonal normalized to +1. Directed sign bit at (i,j) is x_{ij} XOR [i>j].
eq = []
for i, j in pairs:
    if G[i, j]:
        continue
    a, b = sorted(neighbors[i] & neighbors[j])
    mask, rhs = 0, 1
    for u, h in product((i, j), (a, b)):
        mask ^= 1 << eid[min(u, h), max(u, h)]
        rhs ^= int(u > h)
    assert mask.bit_count() == 4
    eq.append((mask, rhs, (i, j, a, b)))

def eliminate(order):
    piv, best = {}, None
    for k in order:
        m, b, _ = eq[k]
        trace = 1 << k
        while m:
            p = m.bit_length() - 1
            if p not in piv:
                piv[p] = (m, b, trace)
                break
            mm, bb, tt = piv[p]
            m, b, trace = m ^ mm, b ^ bb, trace ^ tt
        if not m and b and (best is None or trace.bit_count() < best.bit_count()):
            best = trace
    return piv, best

piv, witness = eliminate(range(len(eq)))
print("variables, equations, coefficient rank, augmented rank:",
      len(edges), len(eq), len(piv), len(piv) + int(witness is not None))

if witness is not None:
    # Vary only the elimination order to find a shorter certificate.
    representatives = {}
    for k, (m, b, _) in enumerate(eq):
        representatives.setdefault((m, b), k)
    rng = Random(5611)
    for _ in range(80):
        priority = list(range(n))
        rng.shuffle(priority)
        keys = list(representatives.values())
        rng.shuffle(keys)
        keys.sort(key=lambda k: max(priority[v] for v in eq[k][2]))
        _, w = eliminate(keys)
        assert w is not None
        if w.bit_count() < witness.bit_count():
            witness = w
    cert = [eq[k] for k in range(len(eq)) if (witness >> k) & 1]
    lhs, rhs = 0, 0
    uses = Counter()
    for m, b, (i, j, a, c) in cert:
        lhs ^= m
        rhs ^= b
        uses.update(tuple(sorted(e)) for e in product((i, j), (a, c)))
    assert (lhs, rhs) == (0, 1) and all(t % 2 == 0 for t in uses.values())
    print("certificate (row i,row j,common a,common b):", [q for _, _, q in cert])
    print("equation RHSs:", [b for _, b, _ in cert])
    print("edge multiplicity histogram:", dict(Counter(uses.values())), "XOR:", (lhs, rhs))
    used = sorted({v for _, _, q in cert for v in q})
    print("certificate vertex -> hex mask on lexicographically sorted normalized PG points:",
          {v: hex(sum(1 << p for p in V[v])) for v in used})
else:
    x = 0
    for p, (m, b, _) in sorted(piv.items()):
        x |= (b ^ ((m & x).bit_count() & 1)) << p
    assert all(((m & x).bit_count() & 1) == b for m, b, _ in eq)
    W = I.copy()
    for k, (i, j) in enumerate(edges):
        W[i, j] = 1 - 2*((x >> k) & 1)
        W[j, i] = -W[i, j]
    assert np.array_equal(np.abs(W), B) and np.array_equal(W @ W.T, 11*I)
    swap = np.array([[0, 1], [1, 0]], dtype=np.int64)
    A = np.kron(W == 1, np.eye(2, dtype=np.int64)) + np.kron(W == -1, swap)
    P = np.kron(I, swap)
    target = 10*np.eye(112, dtype=np.int64) + np.ones((112, 112), dtype=np.int64) - P
    assert A.shape == (112, 112) and np.all(A.sum(0) == 11) and np.all(A.sum(1) == 11)
    assert np.array_equal(A @ A.T, target) and np.array_equal(A.T @ A, target)
    print("upper-edge negative sign mask, lex edge order, LSB first:", hex(x))
    print("lift: 112x112, all row and column sums 11; both Grams equal 10I+J-P")
```
