```python
from itertools import combinations_with_replacement
from math import comb
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix

# Fix W={0,...,7}. Its stabilizer acts on the three other W-cosets
# by S3, a common GL(3,2), and translations (u,v,u^v).
def mask_table(perm):
    out = [0]
    for p in perm:
        out += [m | (1 << p) for m in out]
    return out

lin = [tuple((a if x & 1 else 0) ^ (b if x & 2 else 0) ^
             (c if x & 4 else 0) for x in range(8))
       for a in range(1, 8) for b in range(1, 8) if b != a
       for c in range(1, 8) if c not in (a, b, a ^ b)]
assert len(lin) == 168
lm = list(map(mask_table, lin))
tr = [mask_table([x ^ p for x in range(8)]) for p in range(8)]
typ = [min(t[m] for t in tr) for m in range(256)]
shift = [next(p for p in range(8) if tr[p][typ[m]] == m) for m in range(256)]
types = sorted(set(typ))
K = {m: [p for p in range(8) if tr[p][m] == m] for m in types}
outside = [sum(1 << x for x in range(1, 32) if (x & n).bit_count() % 2)
           for n in range(1, 32)]

Ds = []
all_weight, span_weight = Counter(), Counter()
for w in range(0, 256, 2):  # zero is never in D
    ws = {t[w] for t in lm}
    if w != min(ws):
        continue
    aut = [j for j, t in enumerate(lm) if t[w] == w]
    seen = set()
    for triple in combinations_with_replacement(types, 3):
        if triple in seen:
            continue
        i, j, k = triple
        placements, stab = set(), []
        for g in aut:
            x, y, z = lm[g][i], lm[g][j], lm[g][k]
            target = tuple(sorted((typ[x], typ[y], typ[z])))
            placements.add(target)
            if target == triple:
                stab.append((g, shift[x] ^ shift[y] ^ shift[z]))
        seen.update(placements)
        # Once the three translation types are fixed, only the sum of
        # their shifts survives, modulo the sum of their stabilizers.
        ker = {a ^ b ^ c for a in K[i] for b in K[j] for c in K[k]}
        red = [min(p ^ u for u in ker) for p in range(8)]
        phases = sorted(set(red))
        orders = 1 if i == k else (3 if i == j or j == k else 6)
        total = (len(ws) * len(placements) * orders *
                 (8 // len(K[i])) * (8 // len(K[j])) * (8 // len(K[k])))
        used = set()
        for p in phases:
            if p in used:
                continue
            orbit = {red[lin[g][p] ^ delta] for g, delta in stab}
            assert p in orbit and not (used & orbit)
            used.update(orbit)
            mult, rem = divmod(total * len(orbit), len(phases))
            assert rem == 0
            d = w | (i << 8) | (j << 16) | (tr[p][k] << 24)
            n = d.bit_count()
            all_weight[n] += mult
            if all(d & h for h in outside):
                Ds.append(d)
                span_weight[n] += mult
        assert used == set(phases)

assert all(all_weight[n] == comb(31, n) for n in range(32))
for n in range(32):
    expected = sum(t * (-1)**(5-i) * 2**comb(5-i, 2) * comb(2**i-1, n)
                   for i, t in enumerate((1, 31, 155, 155, 31, 1)))
    assert span_weight[n] == expected
assert len(set(Ds)) == len(Ds)
print("spanning pair orbits:", len(Ds), "labeled D at fixed W:", sum(span_weight.values()),
      flush=True)

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length() - 1
        m ^= u

def coset(S, v):
    return sum(1 << (x ^ v) for x in bits(S))

sub = [{1}]
for q in range(5):
    sub.append({S | coset(S, v) for S in sub[-1] for v in range(1, 32)
                if not ((S >> v) & 1)})
assert list(map(len, sub)) == [1, 31, 155, 155, 31, 1]

# Rank-six ambient subspaces grouped ONLY by affine translations by W.
# These fix every D pointwise and preserve the 24 affine columns.
layers = [[] for _ in range(7)]
for q, spaces in enumerate(sub):
    for S in sorted(spaces):
        layers[q].append([S])
        remaining = {coset(S, v) for v in range(32)}
        while remaining:
            T = min(remaining)
            v = next(bits(T))
            ts = sorted({coset(S, v ^ w) for w in range(8)})
            remaining.difference_update(ts)
            layers[q+1].append([S | (u << 32) for u in ts])
ambient = [[f for orb in layer for f in orb] for layer in layers]
assert list(map(len, ambient)) == [1, 63, 651, 1395, 651, 63, 1]
aff = ((1 << 24) - 1) << 40
inc, needs = {}, []
for h in range(7):
    highs = np.array(ambient[h], dtype=np.uint64)
    offsets = np.cumsum([0] + [len(o) for o in layers[h][:-1]])
    for l in range(h):
        lows = np.array([o[0] for o in layers[l]], dtype=np.uint64)[:, None]
        contains = (highs & lows) == lows
        inc[l, h] = csr_matrix(np.add.reduceat(contains, offsets, axis=1, dtype=np.int64))
    row = []
    for orb in layers[h]:
        f = orb[0]
        # The intersection with the columns spans f iff it hits the
        # complement of each hyperplane in f.
        clauses = set()
        if h:
            for u in ambient[h-1]:
                if (f & u) == u and not ((f ^ u) & aff):
                    clauses.add((f ^ u) & 0xffffffff)
        minimal = []
        for m in sorted(clauses, key=int.bit_count):
            if not any((s & m) == s for s in minimal):
                minimal.append(m)
        row.append(minimal)
    needs.append(row)

xs = (0, 1, 2)
C = [np.array([(-x)**g for x in xs], dtype=np.int64) for g in range(7)]
Q = [np.array([(-1)**g * sum(x**j for j in range(g+1)) for x in xs],
              dtype=np.int64) for g in range(7)]
distinct, ratios_by_size, signs = set(), {}, Counter()
best = first_bad = None
clauses = {m for row in needs for clause in row for m in clause}
for start in range(0, len(Ds), 256):
    ds = np.array(Ds[start:start+256], dtype=np.uint64)
    n = len(ds)
    hits = {m: (ds & m) != 0 for m in clauses}
    V = {}
    for l in range(6, -1, -1):
        nr = len(layers[l])
        val = np.broadcast_to(C[6-l][None, :, None], (nr, 3, n)).copy()
        for h in range(l+1, 7):
            sums = (inc[l, h] @ V[h]).reshape(nr, 3, n)
            val -= Q[h-l][None, :, None] * sums
        ok = np.ones((nr, n), dtype=bool)
        for t, clause in enumerate(needs[l]):
            for m in clause:
                ok[t] &= hits[m]
        val *= ok[:, None, :]
        V[l] = val.reshape(nr, 3*n)
    for d, vals in zip(ds.tolist(), V[0].reshape(3, n).T.tolist()):
        a, h1, h2 = vals
        s, rs = divmod(h1 - 32*a, 2)
        t, rt = divmod(h2 - 243*a, 6)
        assert not (rs or rt)
        b = t - 2*s
        c = s - 4*b
        disc = b*b - 4*a*c
        signs[(min(a, b, c) > 0, (disc > 0) - (disc < 0))] += 1
        distinct.add((a, b, c))
        record = (d, (a, b, c), tuple(vals), disc)
        if disc < 0 and first_bad is None:
            first_bad = record
        if a*c > 0:
            ratio = Fraction(b*b, a*c)
            if best is None or ratio < best[0]:
                best = (ratio, record)
            size = d.bit_count()
            if size not in ratios_by_size or ratio < ratios_by_size[size]:
                ratios_by_size[size] = ratio

print("distinct Gamma:", len(distinct), "counts (all coefficients positive, sign of delta):",
      dict(signs))
print("minimum b^2/(ac):", best[0])
print("minimum ratios by |D| at 5,10,15,20,25,30,31:",
      [(n, str(ratios_by_size[n])) for n in (5, 10, 15, 20, 25, 30, 31)])
print("first negative:", first_bad, flush=True)

# Independent polynomial computation on individual flats. Construct them
# as DISTINCT intersections (no orbit counts or spanning predicates).
def rank(m):
    basis = [0]*6
    for v in bits(m):
        while v:
            j = v.bit_length()-1
            if not basis[j]:
                basis[j] = v
                break
            v ^= basis[j]
    return sum(bool(x) for x in basis)

def from_definitions(d):
    cols = aff | d
    flats = sorted({f & cols for level in ambient for f in level}, key=lambda f: (rank(f), f))
    r = list(map(rank, flats))
    up = [[j for j in range(i+1, len(flats)) if (flats[j] & f) == f]
          for i, f in enumerate(flats)]
    H = [None]*len(flats)
    H[-1] = [1]
    for s in range(len(flats)-2, -1, -1):
        ans = [0]*(6-r[s])
        # revchi[s,u] has coefficient mu[s,v] contributed at rank(v)-rank(s).
        rows = {u: [0]*(r[u]-r[s]+1) for u in up[s]}
        for u in [s] + up[s]:
            g = r[u]-r[s]
            mu = 1 if u == s else -sum(rows[u])
            if u != s:
                rows[u][g] = mu
                assert sum(rows[u]) == 0
                q = 0
                for j, coeff in enumerate(rows[u][:-1]):
                    q -= coeff  # coefficient after exact division by x-1
                    for k, v in enumerate(H[u]):
                        ans[j+k] += (-1)**g * q*v
            for v in up[u]:
                rows[v][g] += mu
        H[s] = ans
    return H[0], [r.count(i) for i in range(7)]

for label, record in ([("minimum", best[1])] +
                      ([("negative", first_bad)] if first_bad is not None else [])):
    d, (a, b, c), vals, delta = record
    H, fvec = from_definitions(d)
    assert H == [a, 5*a+b, 10*a+3*b+c, 10*a+3*b+c, 5*a+b, a]
    assert vals == tuple(sum(v*x**j for j, v in enumerate(H)) for x in xs)
    print(label, "W basis: 00001 00010 00100; D:", " ".join(f"{v:05b}" for v in bits(d)))
    print("gamma:", (a, b, c), "delta:", delta, "H*(0,1,2):", vals,
          "H* coefficients ascending:", H, "flats by rank:", fvec)
```
