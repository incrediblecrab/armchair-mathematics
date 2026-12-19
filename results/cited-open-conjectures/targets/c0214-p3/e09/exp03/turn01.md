```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial, lcm, prod
import numpy as np

def multiply(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out

def evaluate(p, t):
    v = 0
    for a in reversed(p):
        v = v*t + a
    return v

def strict_partition(S):
    p = tuple(sum(r == i for r, j in S) for i in range(1, max(r for r, j in S)+1))
    assert p[-1] > 0 and all(a > b for a, b in zip(p, p[1:]))
    assert S == {(i, j) for i, a in enumerate(p, 1) for j in range(i, i+a)}
    return p

def interpolation_basis(d, w):
    n = (d-w)//2 + 1
    F = [1]
    for j in range(w):
        F = multiply(F, [j, 1])
    if (d-w) % 2:
        F = multiply(F, [w-1, 2])
    X = [k*(k+w-1) for k in range(1, n+1)]
    polys, dens = [], []
    for k, x in enumerate(X, 1):
        p = F
        for y in X:
            if x != y:
                p = multiply(p, [-y, w-1, 1])
        polys.append(p)
        dens.append(evaluate(F, k)*prod(x-y for y in X if y != x))
    D = lcm(*dens)
    return D, [[a*(D//b) for a in p] for p, b in zip(polys, dens)]

def ideal_lattice(cells):
    bit = {c: 1 << i for i, c in enumerate(cells)}
    assert len(bit) <= 64
    states = np.array([0], dtype=np.uint64)
    for i, j in cells:
        pred = np.uint64(bit.get((i-1,j), 0) | bit.get((i,j-1), 0))
        b = np.uint64(bit[i,j])
        states = np.concatenate((states, states[(states & pred) == pred] | b))
    edges = []
    for i, j in cells:
        b = np.uint64(bit[i,j])
        succ = np.uint64(bit.get((i+1,j), 0) | bit.get((i,j+1), 0))
        dst = np.flatnonzero((states & (b | succ)) == b)
        parents = states[dst] ^ b
        src = np.searchsorted(states, parents)
        assert np.array_equal(states[src], parents)
        edges.append((src.astype(np.int32), dst.astype(np.int32)))
    return bit, states, edges

def zeta(v, edges):
    # Between nested ideals, adding the difference in cell order is a unique path.
    for src, dst in edges:
        v[dst] += v[src]

def batch(m, w, lower):
    lo, hi = 2*m, 2*m+w-1
    outer = {(i, s-i) for s in range(2, hi+1) for i in range(1, s//2+1)}
    inner = {c for c in outer if sum(c) < lo or (sum(c) == lo and c[0] in lower)}
    mu = strict_partition(inner)
    cells = sorted(outer-inner)
    bit, states, edges = ideal_lattice(cells)
    d = len(cells)-2
    D, basis = interpolation_basis(d, w)
    n = len(basis)
    cases = []
    for a, b in combinations(range(2, hi//2), 2):
        if b == a+1:
            continue
        holes = {(a, hi-a), (b, hi-b)}
        lam = strict_partition(outer-holes)
        P = outer-inner-holes
        assert len(P) == d
        for i, j in P:
            assert i+j == lo or (i-1,j) in P or (i,j-1) in P
            assert i+j == hi or (i+1,j) in P or (i,j+1) in P
        missing = np.uint64(sum(bit[c] for c in holes))
        target = states[-1] ^ missing
        idx = int(np.searchsorted(states, target))
        assert states[idx] == target
        ideals = int(np.count_nonzero((states & missing) == 0))
        cases.append(((a,b), lam, idx, ideals))
    indices = [c[2] for c in cases]
    v = np.ones(len(states), dtype=object)  # Z^1 from the empty ideal
    counts = [v[indices].tolist()]
    for k in range(2, n+2):  # last evaluation is not used to fit
        zeta(v, edges)
        counts.append(v[indices].tolist())

    slopes, bad = [], {}
    signs = Counter()
    for s, vals in enumerate(zip(*counts)):
        assert vals[0] == 1 and vals[1] == cases[s][3]
        p = [sum(a*b for a,b in zip(vals[:n], col)) for col in zip(*basis)]
        assert len(p) == d+1 and p[0] == 0 and p[-1] > 0
        assert evaluate(p, n+1) == D*vals[-1]
        slopes.append(Fraction(p[1], D))
        signs.update((a > 0)-(a < 0) for a in p[1:])
        if min(p) < 0:
            bad[s] = p

    if bad:
        # Independent coefficient reconstruction from (Z-I)^j, without reciprocity.
        v = np.zeros(len(states), dtype=object)
        v[0] = 1
        chain = {s: [] for s in bad}
        for j in range(1, d+1):
            prev = v.copy()
            zeta(v, edges)
            v -= prev
            for s in bad:
                chain[s].append(int(v[indices[s]]))
        for s, p in bad.items():
            f, q = [1], [0]*(d+1)
            for j, c in enumerate(chain[s], 1):
                f = multiply(f, [1-j, 1])
                scale = c*(factorial(d)//factorial(j))
                for i, a in enumerate(f):
                    q[i] += scale*a
            assert all(a*D == b*factorial(d) for a, b in zip(q, p))
        s = next(iter(bad))
        r = next(i for i, a in enumerate(bad[s]) if a < 0)
        print("CERTIFICATE", "lambda", cases[s][1], "mu", mu, "degree", r,
              "coefficient", Fraction(bad[s][r], D), "C_1..C_d", chain[s], flush=True)

    low, high = min(slopes), max(slopes)
    u = slopes.index(low)
    print("BATCH", (m,w,lower), "area", d, "masks", len(cases),
          "distinct slopes", len(set(slopes)),
          "min", str(low), "at", cases[u][0], "multiplicity", slopes.count(low),
          "max", str(high), "at", cases[slopes.index(high)][0],
          "nonconstant coeffs (+,0,-)", tuple(signs[k] for k in (1,0,-1)), flush=True)
    witness = (low, m, w, lower, cases[u][0], cases[u][1], mu,
               tuple(row[u] for row in counts[:3]))
    return len(cases), signs, witness

total, signs, winners = 0, Counter(), []
for m in (6,7,8):
    for w in (6,7):
        for lower in ((2,4),(3,5)):
            count, sg, witness = batch(m,w,lower)
            total += count
            signs.update(sg)
            winners.append(witness)
print("TOTAL shapes", total, "nonconstant coeffs (+,0,-)", tuple(signs[k] for k in (1,0,-1)))
print("MIN (slope,m,w,lower,upper,lambda,mu,Omega(1..3))", min(winners))
```
