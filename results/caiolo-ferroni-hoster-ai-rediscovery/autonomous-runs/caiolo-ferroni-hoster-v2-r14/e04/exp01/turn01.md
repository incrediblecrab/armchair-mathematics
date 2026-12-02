```python
from itertools import combinations, product
from functools import cache
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix, eye

# Two bits per F4 coordinate; 2 denotes omega. Canonicalize scalar multiples.
def omega(v):
    a, b = v & 341, (v >> 1) & 341
    return b | ((a ^ b) << 1)

scale = [[0] * 1024, list(range(1024)), [omega(v) for v in range(1024)],
         [v ^ omega(v) for v in range(1024)]]
rep = [min(scale[a][v] for a in (1, 2, 3)) for v in range(1024)]
pg = {d: [v for v in range(1, 4**d) if rep[v] == v] for d in range(1, 6)}
ix = {d: {v: i for i, v in enumerate(pg[d])} for d in pg}

@cache
def charts(d, k):
    # Each chart maps the ordered projective points of F4^k into F4^d.
    if k == 1:
        return [(i,) for i in range(len(pg[d]))]
    result = []
    coeff = [tuple((v >> (2*i)) & 3 for i in range(k)) for v in pg[k]]
    for piv in combinations(range(d), k):
        free = [(i, 2*j) for i, p in enumerate(piv)
                for j in range(p+1, d) if j not in piv]
        for vals in product(range(4), repeat=len(free)):
            basis = [1 << (2*p) for p in piv]
            for (i, shift), a in zip(free, vals):
                basis[i] |= a << shift
            chart = []
            for c in coeff:
                v = 0
                for a, u in zip(c, basis):
                    v ^= scale[a][u]
                chart.append(ix[d][rep[v]])
            result.append(tuple(chart))
    return result

spaces = {d: charts(5, d) for d in range(1, 5)}
sizes = [1] + [len(spaces[d]) for d in range(1, 5)] + [1]
assert sizes == [1, 341, 5797, 5797, 341, 1]
bits = [1 << i for i in range(341)]
down = {(j, 1): np.array(spaces[j], dtype=np.int32) for j in (2, 3, 4)}
for k in (2, 3):
    lookup = {sum(bits[p] for p in U): i for i, U in enumerate(spaces[k])}
    assert len(lookup) == sizes[k]
    for j in range(k+1, 5):
        local = charts(j, k)
        down[j, k] = np.array([
            [lookup[sum(bits[U[p]] for p in V)] for V in local]
            for U in spaces[j]], dtype=np.int32)

def flags(ground):
    n = {1: ground.astype(np.int64)}
    live = {1: ground}
    for j in (2, 3, 4):
        n[j] = n[1][down[j, 1]].sum(axis=1)
        # Nonspanning iff an ambient hyperplane of U contains every retained point in U.
        live[j] = n[j] > n[j-1][down[j, j-1]].max(axis=1)
    D, alpha = {}, [1] + [0]*15
    for j in range(1, 5):
        bit = 1 << (j-1)
        D[bit] = live[j].astype(np.int64)
        for m in range(1, bit):
            D[bit | m] = live[j] * D[m][down[j, m.bit_length()]].sum(axis=1)
        for m in range(bit, 2*bit):
            alpha[m] = int(D[m].sum())
    beta = alpha.copy()
    for bit in (1, 2, 4, 8):
        for m in range(16):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    return (beta[15], beta[14]+beta[13]+beta[11], beta[10]), alpha, live, n

binary = [sum(((v >> i) & 1) << (2*i) for i in range(5)) for v in range(32)]
base = {ix[5][rep[v]] for v in binary[1:]}

def geometry(J, w, b):
    start = link = 0
    for length in J:
        link |= ((1 << (length-1))-1) << start
        start += length
    pts, overlap = set(base), set()
    for v in range(1, 32):
        jv = (v >> 1) & link  # Jordan blocks have superdiagonal ones.
        p = ix[5][rep[binary[v] ^ scale[2][binary[jv]]]]
        assert (p in base) == (jv == 0)
        if ((w & v).bit_count() & 1) == b:
            pts.add(p)
    g = np.zeros(341, dtype=bool)
    g[list(pts)] = True
    return g

records = []
for J in ((5,), (3, 2), (2, 2, 1)):
    for b in (0, 1):
        group = []
        for w in range(1, 32):
            (A, B, C), _, _, _ = flags(geometry(J, w, b))
            assert min(A, B, C) > 0
            row = (Fraction(B*B, 4*A*C), J, w, b, A, B, C)
            group.append(row)
        records.extend(group)
        best = min(group)
        print("J,b", J, b, "distinct triples", len({r[4:] for r in group}),
              "min/max ratio", best[0], max(group)[0], "minimizing w",
              [r[2] for r in group if r[0] == best[0]], "ABC", best[4:], flush=True)

ratio, J, w, b, A, B, C = min(records)
print("total, distinct, below 2, below 1:", len(records), len({r[4:] for r in records}),
      sum(r[0] < 2 for r in records), sum(r[0] < 1 for r in records))
print("global minimizing (J,w,b):", [r[1:4] for r in records if r[0] == ratio])
print("min B-A-C:", min(B-A-C for _, _, _, _, A, B, C in records))
_, alpha, live, n = flags(geometry(J, w, b))
print("best alpha by mask:", alpha, "retained line sizes:", sorted(Counter(n[2][live[2]]).items()))
print("best ratio, B^2-4AC, B^2-8AC:", ratio, B*B-4*A*C, B*B-8*A*C)

# Independent signed reversed-kernel inversion for the global minimizer.
# Z[i,j] is rectangular zeta on retained flats of ranks i,j.
ids = {i: np.flatnonzero(live[i]) for i in live}
ids[0] = ids[5] = np.array([0])
Z = {}
for i, j in combinations(range(6), 2):
    if i == 0 or j == 5:
        Z[i, j] = csr_matrix(np.ones((len(ids[i]), len(ids[j])), dtype=np.int64))
    else:
        t = down[j, i][ids[j]]
        ptr = np.arange(0, t.size+1, t.shape[1], dtype=np.int32)
        adj = csr_matrix((np.ones(t.size, dtype=np.int64), t.ravel(), ptr),
                         shape=(len(ids[j]), sizes[i]))
        Z[i, j] = adj[:, ids[i]].T.tocsr()

H = {5: [np.ones(1, dtype=np.int64)]}
for i in reversed(range(5)):
    mu = {i: eye(len(ids[i]), dtype=np.int64, format="csr")}
    H[i] = [np.zeros(len(ids[i]), dtype=np.int64) for _ in range(5-i)]
    for j in range(i+1, 6):
        pref = csr_matrix(Z[i, j].shape, dtype=np.int64)
        for k in range(i, j):
            pref = pref + mu[k] @ Z[k, j]
            # Coefficient in degree k-i after division by x-1 is minus
            # the prefix sum of numerator coefficients through degree k-i.
            for ell, h in enumerate(H[j]):
                H[i][k-i+ell] += (-1)**(j-i+1) * (pref @ h)
        mu[j] = -pref
quartic = [int(h[0]) for h in H[0]]
assert quartic == [A, 4*A+B, 6*A+2*B+C, 4*A+B, A]
print("kernel H* ascending:", quartic, "mu(bottom,top):", int(mu[5][0, 0]))
if ratio < 1:
    from sympy import Poly, symbols, oo
    x = symbols("x")
    sf = Poly.from_list(quartic[::-1], x).sqf_part()
    print("squarefree degree and exact number of real roots:", sf.degree(), sf.count_roots(-oo, oo))
```
