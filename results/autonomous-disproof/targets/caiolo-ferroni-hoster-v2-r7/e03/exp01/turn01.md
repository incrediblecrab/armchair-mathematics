```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb

import numpy as np
import sympy as sp

V = tuple(range(1, 7))
T = tuple(tuple(map(int, s)) for s in
          "123 124 135 146 156 236 245 256 345 346".split())
base = frozenset(T)
missing = tuple(sorted(set(combinations(V, 3)) - base))
edges = {e: i for i, e in enumerate(combinations(V, 2))}
tet_needs = [frozenset(combinations(v, 3)) - base for v in combinations(V, 4)]
t = sp.symbols("t")

group = []
for perm in permutations(V):
    def image(a):
        return tuple(sorted(perm[i-1] for i in a))
    if frozenset(map(image, T)) == base:
        group.append(tuple(missing.index(image(a)) for a in missing))

def boundary(triangles):
    C = np.zeros((15, len(triangles)), dtype=np.int64)
    for col, (i, j, k) in enumerate(triangles):
        C[edges[j, k], col] = C[edges[i, j], col] = 1
        C[edges[i, k], col] = -1
    return C

def subset_ranks(C, p, sizes):
    # Eliminate once. The number of kernel words supported inside S
    # is exactly p**(|S|-rank(S)).
    A = C.copy() % p
    n = A.shape[1]
    piv = []
    for c in range(n):
        k = len(piv)
        nz = np.flatnonzero(A[k:, c])
        if not len(nz):
            continue
        j = k + int(nz[0])
        A[[k, j]] = A[[j, k]]
        A[k] = A[k] * pow(int(A[k, c]), -1, p) % p
        factors = A[:, c].copy()
        factors[k] = 0
        A = (A - factors[:, None] * A[k]) % p
        piv.append(c)
    free = sorted(set(range(n)) - set(piv))
    f = len(free)
    K = np.zeros((f, n), dtype=np.int64)
    K[:, free] = np.eye(f, dtype=np.int64)
    K[:, piv] = -A[:len(piv), free].T % p
    assert not np.any((C @ K.T) % p)
    coeff = np.array(list(product(range(p), repeat=f)), dtype=np.int64)
    words = (coeff.reshape(p**f, f) @ K) % p
    supports = (words != 0) @ (1 << np.arange(n, dtype=np.int64))
    counts = np.bincount(supports, minlength=1 << n)
    for i in range(n):
        v = counts.reshape(-1, 2, 1 << i)
        v[:, 1] += v[:, 0]
    rk = sizes.copy()
    for j in range(1, f+1):
        rk[counts == p**j] -= j
    assert np.array_equal(p**(sizes-rk), counts)
    assert rk[-1] == len(piv) == 10
    assert rk[1023] == (9 if p == 2 else 10)
    assert np.array_equal(rk[:1023], sizes[:1023])
    return rk

def dual_chow(rk, sizes, n):
    N, r = len(rk), int(rk[-1])
    flat = np.ones(N, dtype=bool)
    for i in range(n):
        R = rk.reshape(-1, 2, 1 << i)
        F = flat.reshape(-1, 2, 1 << i)
        F[:, 0] &= R[:, 1] > R[:, 0]
    levels = [np.flatnonzero(flat & (rk == j)) for j in range(r+1)]
    assert levels[0].tolist() == [0] and levels[r].tolist() == [N-1]

    # Back substitution in A H* = B, using a superset sum for each rank.
    h = np.zeros((N, r+1), dtype=np.int64)
    for j, idx in enumerate(levels):
        h[idx, r-j] = (-1)**(r-j)
    for k in range(r, 0, -1):
        w = r-k+1
        z = np.zeros((N, w), dtype=np.int64)
        z[levels[k]] = h[levels[k], :w]
        # Bound every intermediate integer before doing fixed-width additions.
        bound = int(np.abs(z).max()) * len(levels[k])
        assert int(np.abs(h).max()) + (r+1)*bound < 2**62
        for i in range(n):
            Z = z.reshape(-1, 2, 1 << i, w)
            Z[:, 0] += Z[:, 1]
        for j in range(k):
            idx, gap = levels[j], k-j
            contribution = (-1)**gap * z[idx]
            for a in range(gap+1):
                h[idx, a:a+w] -= contribution
    for j in range(r):
        part = h[levels[j]]
        assert not np.any(part[:, r-j:])
        assert np.array_equal(part[:, :r-j], part[:, :r-j][:, ::-1])
    H = tuple(map(int, h[0, :r]))
    mu = int(np.where(sizes[rk == r] % 2, -1, 1).sum())
    assert H[0] == (-1)**r * mu > 0
    return H, int(flat.sum())

def gamma_sturm(H):
    d = len(H)-1
    rem, g = list(H), []
    for i in range(d//2+1):
        a = rem[i]
        g.append(a)
        for j in range(d-2*i+1):
            rem[i+j] -= a*comb(d-2*i, j)
    assert not any(rem)
    P = sp.Poly.from_list(g[::-1], gens=t, domain=sp.QQ)
    Q = P.exquo(P.gcd(P.diff()))
    seq = Q.sturm()
    def variations(values):
        signs = [int(sp.sign(x)) for x in values if x != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    vm = variations([(-1)**s.degree()*s.LC() for s in seq])
    vz = variations([s.TC() for s in seq])
    return tuple(g), (int(Q.degree()), vm, vz)

print("Vertex stabilizer order:", len(group))
print("Hhalf lists [x^0] through [x^4]; append its reversal to get full H*.")
print("Sturm tuple = (square-free degree, variations at -infinity, variations at 0).")
outcomes, delta_types = Counter(), Counter()
gammas = []
for k in range(2, 6):
    seen = set()
    retained = labelled = all_orbits = 0
    n = 10+k
    sizes = np.fromiter((i.bit_count() for i in range(1 << n)), dtype=np.int64)
    for ids in combinations(range(10), k):
        if ids in seen:
            continue
        orbit = {tuple(sorted(g[i] for i in ids)) for g in group}
        seen.update(orbit)
        all_orbits += 1
        add = tuple(missing[i] for i in ids)
        tetra = sum(need <= frozenset(add) for need in tet_needs)
        if not tetra:
            continue
        retained += 1
        labelled += len(orbit)
        print("add", ",".join("".join(map(str, a)) for a in add),
              "orbit", len(orbit), "tetrahedra", tetra)
        C = boundary(T + add)
        pair = []
        for p in (2, 3):
            rk = subset_ranks(C, p, sizes)
            H, nf = dual_chow(rk, sizes, n)
            G, st = gamma_sturm(H)
            gammas.append(G)
            pair.append((rk, G))
            outcomes[p, st] += 1
            print("  F%d" % p, "flats", nf, "Hhalf", H[:5], "G", G, "Sturm", st,
                  "DEFICIT" if st[1]-st[2] < st[0] else "pass", flush=True)
        (r2, g2), (r3, g3) = pair
        ix = np.flatnonzero(r2 != r3)
        profile = Counter((int(sizes[i]), int(r2[i]), int(r3[i])) for i in ix)
        delta = tuple(b-a for a, b in zip(g2, g3))
        delta_types[tuple(sorted(profile.items())), delta] += 1
    assert len(seen) == comb(10, k)
    print("k", k, "all orbits", all_orbits, "retained orbits", retained,
          "retained labelled sets", labelled, flush=True)

print("Sturm outcomes by field:", dict(outcomes))
print("Rank differences {(size,r2,r3): count}, G3-G2, number of orbits:")
for (profile, delta), count in delta_types.items():
    print(dict(profile), delta, count)

# Look for a short exact sign certificate shared by all the computed quartics.
if all(len(g) == 5 and g[0] > 0 and g[4] > 0 for g in gammas):
    grid = sorted({Fraction(-a, b) for a in range(1, 41) for b in range(1, 65)})
    best = {0: (0, ())}
    for q in grid:
        a, b = q.numerator, q.denominator
        vals = [sum(c*a**i*b**(4-i) for i, c in enumerate(g)) for g in gammas]
        s = 1 if min(vals) > 0 else -1 if max(vals) < 0 else 0
        for j in (2, 1, 0):
            if j in best and s == (-1, 1, -1)[j]:
                cost, points = best[j]
                cand = (cost+abs(a)+b, points+(q,))
                if j+1 not in best or cand < best[j+1]:
                    best[j+1] = cand
    if 3 in best:
        for i, q in enumerate(best[3][1]):
            a, b = q.numerator, q.denominator
            margin = min((-1, 1, -1)[i] * sum(
                c*a**j*b**(4-j) for j, c in enumerate(g)) for g in gammas)
            print("Common separator", str(q), "minimum sign-adjusted b^4 G(a/b)", margin)
```
