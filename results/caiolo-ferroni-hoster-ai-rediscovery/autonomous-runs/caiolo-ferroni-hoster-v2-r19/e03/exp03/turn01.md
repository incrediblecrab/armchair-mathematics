```python
from collections import Counter
from itertools import combinations, permutations, product
from math import comb
import numpy as np
import sympy as sp

left, right = (1, 2, 3), (4, 5, 6)
base = tuple(combinations((0,) + left, 2)) + tuple(combinations((0,) + right, 2))
cross = tuple(product(left, right))
actions = []
for p, q in product(permutations(left), permutations(right)):
    for swap in (False, True):
        actions.append(tuple((q[b-4]-3, p[a-1]+3) if swap else (p[a-1], q[b-4])
                             for a, b in cross))

def canonical(B):
    idx = [cross.index(e) for e in B]
    return min(tuple(sorted(g[i] for i in idx)) for g in actions)

orbits = Counter(canonical(B) for n in range(1, 5) for B in combinations(cross, n))
assert sum(orbits.values()) == 255
star = ((1, 4), (1, 5), (1, 6))
matching = ((1, 4), (2, 5), (3, 6))
order = [star, matching] + sorted((B for B in orbits if B not in (star, matching)),
                                  key=lambda B: (len(B) != 4, len(B), B))
z = sp.symbols("z")

def test(B):
    edges = base + B
    m = len(edges)
    N = 1 << m
    masks = np.arange(N, dtype=np.int32)
    card = np.fromiter((i.bit_count() for i in range(N)), np.int8, count=N)
    endpoints = [(1 << a) | (1 << b) for a, b in edges]
    independent = np.ones(N, dtype=bool)
    k5 = []
    for W in range(128):
        v = W.bit_count()
        if v < 2:
            continue
        induced = sum(1 << i for i, uv in enumerate(endpoints) if W & uv == uv)
        if v == 5 and induced.bit_count() == 10:
            k5.append(induced)
        if induced.bit_count() > 2*v-3:
            independent &= card[masks & induced] <= 2*v-3

    rank = np.where(independent, card, 0)
    for i in range(m):
        a = rank.reshape(-1, 2, 1 << i)
        np.maximum(a[:, 1], a[:, 0], out=a[:, 1])
    flat = np.ones(N, dtype=bool)
    for i in range(m):
        a = rank.reshape(-1, 2, 1 << i)
        flat.reshape(-1, 2, 1 << i)[:, 0] &= a[:, 1] > a[:, 0]
    r = int(rank[-1])
    assert r == 11 and all(flat[A] and rank[A] == 7 for A in k5)
    if B in (star, matching):
        assert len(k5) == int(B == star)
    if len(B) == 1:
        control = (np.minimum(5, card[masks & 63]) +
                   np.minimum(5, card[(masks >> 6) & 63]) + (masks >> 12))
        assert np.array_equal(rank, control)

    # Solve the top column of Q H* = R, storing coefficients in ascending order.
    ids = [np.flatnonzero(flat & (rank == j)) for j in range(r+1)]
    H = [np.zeros((len(ids[j]), r-j+1), dtype=np.int64) for j in range(r+1)]
    for j in range(r+1):
        H[j][:, r-j] = (-1)**(r-j)
    for j in range(r, 0, -1):
        h = H[j]
        if j != r:
            assert np.all(h[:, -1] == 0) and np.array_equal(h[:, :-1], h[:, -2::-1])
        assert int(h.min()) >= 0
        # Superset zeta transform sums H*_{G,top} over rank-j flats G containing A.
        bound = len(ids[j]) * int(h.max())
        assert bound < 2**63
        w = h.shape[1]
        sums = np.zeros((N, w), dtype=np.int64)
        sums[ids[j]] = h
        for i in range(m):
            a = sums.reshape(-1, 2, 1 << i, w)
            a[:, 0] += a[:, 1]
        for k in range(j):
            d = j-k
            assert int(np.abs(H[k]).max()) + (d+1)*bound < 2**63
            term = sums[ids[k]]
            if d % 2 == 0:
                term = -term
            for shift in range(d+1):
                H[k][:, shift:shift+w] += term

    h = list(map(int, H[0][0]))
    assert h.pop() == 0 and h == h[::-1]
    spanning = card[rank == r]
    mu = len(spanning) - 2*int(np.count_nonzero(spanning % 2))
    assert h[0] == (-1)**r * mu
    gamma = []
    for i in range((r-1)//2+1):
        gamma.append(h[i] - sum(g*comb(r-1-2*j, i-j) for j, g in enumerate(gamma)))
    P = sp.Poly.from_list(gamma[::-1], z, domain=sp.QQ)
    sq = P.sqf_part()
    st = sq.sturm()
    def variations(values):
        signs = [int(sp.sign(v)) for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    vminus = variations([f.LC()*(-1)**f.degree() for f in st])
    vzero = variations([f.eval(0) for f in st])
    print("braces", B, "orbit", orbits[B], "flats", int(flat.sum()),
          "rank7_size10", int(np.count_nonzero(flat & (rank == 7) & (card == 10))),
          "K5", len(k5), "gamma", gamma, "sqdeg,V(-inf),V(0)", (sq.degree(), vminus, vzero),
          flush=True)
    return P, (vminus-vzero == sq.degree())

print("orbit counts by brace count:", dict(sorted(Counter(map(len, orbits)).items())), flush=True)
results = {B: test(B) for B in order}
hits = [B for B, (P, passed) in results.items() if not passed]
print("Sturm deficits:", hits)
if not hits and all(P.degree() == P.sqf_part().degree() == 5 for P, _ in results.values()):
    boxes = [[iv for iv, mult in P.intervals(eps=sp.Rational(1, 10**9))]
             for P, _ in results.values()]
    separators = []
    for j in range(4):
        lo = max(row[j][1] for row in boxes)
        hi = min(row[j+1][0] for row in boxes)
        if lo >= hi:
            break
        for q in range(1, 100001):
            p = sp.ceiling(q*hi)-1
            if p > q*lo:
                separators.append(sp.Rational(p, q))
                break
    if len(separators) == 4:
        print("common separators:", separators)
        for t in separators + [sp.Integer(0)]:
            vals = [int(t.q**5 * P.eval(t)) for P, _ in results.values()]
            print("z =", t, "min,max denominator-cleared evaluations:", min(vals), max(vals))
```
