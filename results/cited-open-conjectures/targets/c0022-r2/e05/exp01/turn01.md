```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from math import comb
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Coordinate j is bit j. Puncturing deletes bit 22.
rows = [0x149f << j for j in range(11)]
W = [0]
for r in rows:
    W += [w ^ r for w in W]
WS = set(W)
assert len(WS) == 2048 and min(w.bit_count() for w in W if w) == 8

def echelon(words):
    piv = {}
    for w in words:
        while w:
            j = w.bit_length() - 1
            if j not in piv:
                piv[j] = w
                break
            w ^= piv[j]
    return piv

# Every functional on C has a unique representative of weight at most three.
def functional(mask):
    return sum((((mask & r).bit_count() & 1) << j) for j, r in enumerate(rows))

assert len({functional(sum(1 << j for j in J))
            for s in range(4) for J in combinations(range(23), s)}) == 2048

# Construct coordinate automorphisms without assuming named Mathieu generators.
# On the complement of a heptad, the disjoint words give affine 4-space labels.
outside = next(w for w in W if w.bit_count() == 16)
points = [j for j in range(23) if outside >> j & 1]
lin = list(echelon(w for w in W if not (w & ~outside)
                   and not (w >> points[0] & 1)).values())
assert len(lin) == 4
label = {j: sum(((r >> j & 1) << i) for i, r in enumerate(lin)) for j in points}
inv = {a: j for j, a in label.items()}
assert len(inv) == 16
gens = [Permutation([(j + 1) % 23 for j in range(23)])]
for t in (1, 2, 4, 8):
    gens.append(Permutation([inv[label[j] ^ t] if j in label else j for j in range(23)]))
for p in gens:
    assert all(sum(1 << p(j) for j in range(23) if r >> j & 1) in WS for r in rows)
G = PermutationGroup(gens)
I = Permutation(list(range(23)))
assert G.order() == 10200960

@lru_cache(None)
def pointfix(points):
    if not points:
        return G
    _, strong = G.schreier_sims_incremental(base=list(points))
    return PermutationGroup([p for p in strong if all(p(j) == j for j in points)] or [I])

def setfix(fixed, active):
    # Pointwise stabilizer plus lifts of adjacent swaps on the active set.
    gs = list(pointfix(fixed + active).generators)
    for i in range(len(active) - 1):
        target = list(active)
        target[i], target[i+1] = target[i+1], target[i]
        p, prefix = I, fixed
        for a, b in zip(active, target):
            if p(a) != b:
                h = pointfix(prefix).orbit_rep(p(a), b)
                assert h is not False
                p = p * h
            prefix += (b,)
        assert [p(j) for j in active] == target
        gs.append(p)
    K = PermutationGroup(gs)
    assert K.order() * comb(23 - len(fixed), len(active)) == pointfix(fixed).order()
    return K

def linear_table(images):
    a = np.empty(1 << len(images), dtype=np.int32)
    a[0] = 0
    for j, image in enumerate(images):
        m = 1 << j
        a[m:2*m] = a[:m] ^ image
    return a

def orbits(tables, N):
    seen = bytearray(N)
    for v in range(N):
        if seen[v]:
            continue
        orb = [v]
        seen[v] = 1
        for x in orb:
            for t in tables:
                y = t[x]
                if not seen[y]:
                    seen[y] = 1
                    orb.append(y)
        yield v, len(orb)

for n in (23, 22):
    fixed = () if n == 23 else (22,)
    mask = (1 << n) - 1
    totals, survivors, example = Counter(), Counter(), {}
    parent = None
    htotal = 0
    for removed in range(1 + int(n == 22)):
        for s in range(4 - removed):
            if s + removed == 0:
                continue
            active = tuple(range(s))
            leader = active + ((22,) if removed else ())
            L = sum(1 << j for j in leader)
            K = setfix(fixed, active)
            hmult = comb(n, s)
            htotal += hmult
            piv = echelon(w & mask for w in W if not ((w & L).bit_count() & 1))
            assert len(piv) == 10
            pivrows = [piv[j] for j in sorted(piv, reverse=True)]
            free = [j for j in range(n) if j not in piv]

            def syndrome(w):
                for r in pivrows:
                    if w & (1 << (r.bit_length()-1)):
                        w ^= r
                return sum(((w >> j & 1) << i) for i, j in enumerate(free))

            def lift(v):
                return sum(((v >> i & 1) << j) for i, j in enumerate(free))

            cbar = syndrome(next(w & mask for w in W if (w & L).bit_count() & 1))
            cols = np.array([syndrome(1 << j) for j in range(n)], dtype=np.int32)
            assert cbar and 0 not in cols and len(set(cols)) == n
            N = 1 << len(free)
            X = np.arange(N, dtype=np.int32)
            nb = X[:, None] ^ cols
            tables = [linear_table([cols[p(j)] for j in free]).tolist() for p in K.generators]
            assert all(t[cbar] == cbar for t in tables)

            # Exact minimum subset weight at each syndrome, hence distance modulo H.
            D = np.full(N, 100, dtype=np.int16)
            D[0] = 0
            for col in cols:
                D = np.minimum(D, 1 + D[X ^ col])
            assert D.max() < 100
            parity = np.array([x.bit_count() & 1 for x in range(N)], dtype=np.int8)
            weights = parity[X[:, None] & cols].sum(axis=1)
            bad = set(map(int, cols)) | {int(a ^ b) for a, b in combinations(cols, 2)}

            def check(v):
                if v in bad:
                    return "non-simple", None
                dist = np.minimum(D, D[X ^ v])
                d = int(dist.max())
                if d < 5:
                    return f"diameter-{d}", None
                delta = dist[nb] - dist[:, None]
                counts = np.stack([(delta == z).sum(axis=1) for z in (-1, 0, 1)], axis=1)
                assert np.all(counts.sum(axis=1) == n)
                c, a, b = [], [], []
                for i in range(d+1):
                    layer = np.flatnonzero(dist == i)
                    ref = counts[layer[0]]
                    mismatch = np.flatnonzero(np.any(counts[layer] != ref, axis=1))
                    if len(mismatch):
                        y = layer[mismatch[0]]
                        return "not-DR", (i, int(layer[0]), tuple(map(int, ref)),
                                          int(y), tuple(map(int, counts[y])))
                    ci, ai, bi = map(int, ref)
                    c.append(ci); a.append(ai); b.append(bi)
                wmin = int(weights[(X != 0) & (parity[X & v] == 0)].min())
                theta = n - 2*wmin
                u = [F(1), F(theta, n)]
                for i in range(1, d):
                    u.append(((theta-a[i])*u[i] - c[i]*u[i-1])/b[i])
                assert (theta-a[d])*u[d] == c[d]*u[d-1]
                T = tuple(i*i*(1-u[1])/(1-u[i]) for i in range(d//2+1, d+1))
                return "DR", (tuple(b[:-1]), tuple(c[1:]), theta, T)

            byorbit, bysize = Counter(), Counter()
            hstatus = None
            for v, size in orbits(tables, N):
                status, cert = check(v)
                if v == cbar:
                    assert size == 1 and status == "DR"
                    if parent is not None:
                        assert parent == cert
                    parent = cert
                    continue
                kind = "H" if v == 0 else "replacement"
                if v == 0:
                    assert size == 1
                    hstatus = (status, cert if status == "not-DR" else None)
                else:
                    byorbit[status] += 1
                    bysize[status] += size
                totals[kind, status] += size * hmult
                if status != "DR":
                    continue
                key = (kind, cert)
                survivors[key] += size * hmult
                example.setdefault(key, (leader, hex(lift(v))))
                B, C, theta, T = cert
                for i, score in enumerate(T[:-2], len(B)//2+1):
                    if score > max(T[-2:]):
                        matrix = pivrows + ([lift(v)] if v else [])
                        print("COUNTEREXAMPLE", n, "generator rows", list(map(hex, matrix)),
                              "IA", B, C, "theta1", theta, "i", i,
                              "T", tuple(map(str, T)), "strict gaps",
                              str(score-T[-2]), str(score-T[-1]), flush=True)
            assert hstatus is not None and sum(bysize.values()) == N-2
            print("n", n, "H leader", leader, "H multiplicity", hmult,
                  "H result", hstatus, "replacement orbit counts", dict(byorbit),
                  "replacement counts per H", dict(bysize), flush=True)
    assert htotal == 2047
    assert sum(v for (k, _), v in totals.items() if k == "replacement") == 2047*((1 << (n-10))-2)
    print("TOTALS", n, dict(totals))
    for (kind, (B, C, theta, T)), count in survivors.items():
        key = (kind, (B, C, theta, T))
        print("SURVIVOR", n, kind, "labeled count", count, "example (leader, ambient v)",
              example[key], "IA", B, C, "theta1", theta, "T", tuple(map(str, T)),
              "interior gaps (vs d-1, vs d)",
              [(str(x-T[-2]), str(x-T[-1])) for x in T[:-2]])
    B, C, theta, T = parent
    print("PARENT CONTROL", n, B, C, theta, tuple(map(str, T)), flush=True)
```
