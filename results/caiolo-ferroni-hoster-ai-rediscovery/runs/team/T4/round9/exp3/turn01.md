```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
import numpy as np
import sympy as sp

U = ["123", "146", "256", "345"]
C = ["124", "135", "156", "236", "245", "346"]
facets = U + C
base = ["".join(e) for e in combinations("12345", 2)]
cones = base + ["16", "26"]
N = 1 << 16
ids = np.arange(N, dtype=np.int32)
cycle = sum(1 << (4 + cones.index(e)) for e in ("12", "15", "25"))
graphs = []
for pair in (False, True):
    for k in range(3):
        for deleted in combinations(base, k):
            A = 15 | sum(1 << (4 + i) for i, e in enumerate(cones)
                         if e not in deleted and (i < 10 or pair))
            graphs.append((pair, deleted, A))
assert len(graphs) == len({A for _, _, A in graphs}) == 112

rows = {}
for i, (a, b, c) in enumerate(facets):
    for e, sign in ((a+b, 1), (a+c, -1), (b+c, 1)):
        rows.setdefault(e, []).append((i, sign))
assert len(rows) == 15 and all(len(v) == 2 for v in rows.values())

def rank_tables():
    tables = {f: np.empty(N, dtype=np.int8) for f in ("Q", "F2")}
    for h in range(1 << 12):
        adj = [[] for _ in facets]
        for e, ((i, s), (j, t)) in rows.items():
            if e in cones and h & (1 << cones.index(e)):
                continue
            sign = -s*t
            adj[i].append((j, sign))
            adj[j].append((i, sign))
        val = [0]*10
        comps = []
        for i in range(10):
            if val[i]:
                continue
            val[i] = 1
            todo = [i]
            mask, balanced = 0, True
            while todo:
                j = todo.pop()
                mask |= 1 << j
                for l, s in adj[j]:
                    v = s*val[j]
                    if not val[l]:
                        val[l] = v
                        todo.append(l)
                    elif val[l] != v:
                        balanced = False
            comps.append((mask & 15, balanced))
        for w in range(16):
            size = h.bit_count() + w.bit_count()
            selected = [bal for need, bal in comps if not (need & ~w)]
            tables["Q"][16*h+w] = size - sum(selected)
            tables["F2"][16*h+w] = size - len(selected)
    return tables

small = [np.array([j for j in range(i+1) if j & i == j], dtype=np.int32)
         for i in range(256)]
def subsets(A):
    return ((small[A >> 8][:, None] << 8) | small[A & 255]).ravel()

def polynomials(rk):
    closure = ids.copy()
    for i in range(16):
        diff = rk[ids | (1 << i)] - rk
        assert np.all((diff == 0) | (diff == 1))
        closure[diff == 0] |= 1 << i
    assert closure[0] == 0
    needed = np.zeros(N, dtype=bool)
    nflats = {}
    for _, _, A in graphs:
        S = subsets(A)
        flats = S[(closure[S] & A) == S]
        needed[flats] = True
        nflats[A] = len(flats)

    H = np.zeros((N, int(rk[-1])), dtype=object)
    H[0, 0] = 1
    for A0 in np.flatnonzero(needed)[1:]:
        A = int(A0)
        S = subsets(A)
        rs = rk[S]
        r = int(rs[-1])
        # Superset inversion of the spanning indicator gives mu(B,A) on
        # flats of M|A, and zero on nonflats, by the closure-fiber identity.
        mu = (rs == r).astype(np.int32)
        width = 1
        while width < len(S):
            z = mu.reshape(-1, 2*width)
            z[:, :width] -= z[:, width:]
            width *= 2
        support = mu != 0
        assert np.array_equal(support, (closure[S] & A) == S)
        assert np.all(needed[S[support]])
        assert np.all(np.where((r-rs) % 2, -mu, mu) >= 0)
        H[A, 0] = abs(int(mu[0]))
        # Theorem 4.1, grouped by the penultimate flat and its rank.
        for b in range(r-1):
            ix = np.flatnonzero(support & (rs == b))
            if len(ix):
                n = max(1, b)
                p = np.abs(mu[ix]).astype(object) @ H[S[ix], :n]
                for j in range(1, r-b):
                    H[A, j:j+n] += p
        assert H[A, 0] > 0 and list(H[A, :r]) == list(H[A, :r])[::-1]
    result = {A: tuple(map(int, H[A, :int(rk[A])])) for _, _, A in graphs}
    return result, nflats

x = sp.Symbol("x")
def sturm_certificate(h):
    p = sp.Poly.from_list(list(reversed(h)), gens=x, domain=sp.QQ)
    s = p.sqf_part()
    seq = s.sturm()
    def variations(vals):
        signs = [int(sp.sign(v)) for v in vals if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (s.degree(), variations([(-1)**q.degree()*q.LC() for q in seq]),
            variations([q.TC() for q in seq]), variations([q.LC() for q in seq]))

tables = rank_tables()
assert (tables["Q"][15], tables["F2"][15]) == (4, 3)
assert all(tables["F2"][w] == w.bit_count() for w in range(15))
poly = {}
cert = {}
for field, rk in tables.items():
    poly[field], flatcounts = polynomials(rk)
    stats = Counter()
    for pair, deleted, A in graphs:
        h = poly[field][A]
        if h not in cert:
            cert[h] = sturm_certificate(h)
        d, vm, vz, vp = cert[h]
        stats[(pair, A & cycle == cycle, len(h)-1, d, vm, vz, vp)] += 1
        if vm-vp < d or vz-vp > 0:
            print("CANDIDATE", field, pair, deleted, h, cert[h], flush=True)
    print(field, "r(U), r(125 cones), r(union):",
          [int(rk[i]) for i in (15, cycle, cycle | 15)])
    print("counts (pair,125 intact,degree,sqfree degree,V-,V0,V+):",
          sorted(stats.items()))
    print("distinct H:", len(set(poly[field].values())),
          "digest:", sha256("\n".join(",".join(map(str, poly[field][A]))
                            for _, _, A in graphs).encode()).hexdigest())
    for pair, deleted, A in graphs:
        if deleted in ((), ("12",)):
            print("example", field, pair, deleted, "flats", flatcounts[A],
                  "H ascending", poly[field][A])
    print(flush=True)
print("matched graph comparisons (pair,125 intact,fields give equal H):",
      sorted(Counter((pair, A & cycle == cycle, poly["Q"][A] == poly["F2"][A])
                     for pair, _, A in graphs).items()))
```
