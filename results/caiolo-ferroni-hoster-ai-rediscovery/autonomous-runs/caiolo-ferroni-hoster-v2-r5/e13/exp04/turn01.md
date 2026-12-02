```python
from collections import defaultdict
from math import comb
import numpy as np
import sympy as sp

t = sp.Symbol("t")
cols = [1 << i for i in range(5)] + [31 ^ (1 << i) for i in range(5)]

def binary_rank(mask):
    piv = [0] * 5
    for i, v in enumerate(cols):
        if mask >> i & 1:
            while v:
                j = v.bit_length() - 1
                if not piv[j]:
                    piv[j] = v
                    break
                v ^= piv[j]
    return sum(bool(v) for v in piv)

br = [binary_rank(i) for i in range(1024)]
odd = [b for b in range(32) if b.bit_count() % 2]
T = [(31 ^ b) | (b << 5) for b in odd]
for h in T:
    assert br[h] == 4
    assert all(br[h ^ (1 << i)] == (4 if h >> i & 1 else 5) for i in range(10))
assert max((h & k).bit_count() for h in T for k in T if h != k) == 3

def make_inverter(sizes, dual):
    shape = tuple(m + 1 for m in sizes)
    grid = np.indices(shape, dtype=np.int16, sparse=True)
    core = sum((v == m).astype(np.int16) * (1 << i)
               for i, (v, m) in enumerate(zip(grid, sizes)))
    pop = np.array([i.bit_count() for i in range(1024)], dtype=np.int16)
    old = np.array([i.bit_count() - 5 + br[1023 ^ i] if dual else br[i]
                    for i in range(1024)], dtype=np.int16)
    base_rank = sum(grid) - pop[core] + old[core]
    exceptions = [1023 ^ h if dual else h for h in T]

    # At class count k there are binom(m-k,l-k) containing subsets of count l.
    def superset_sums(a):
        for axis, m in enumerate(sizes):
            v = np.moveaxis(a, axis, 0)
            for k in range(m):
                for l in range(k + 1, m + 1):
                    w = comb(m-k, l-k)
                    v[k] += v[l] if w == 1 else w * v[l]

    def invert(mask):
        inc = np.zeros(1024, dtype=np.int16)
        for j, h in enumerate(exceptions):
            inc[h] = (mask >> j) & 1
        rk = base_rank + inc[core]
        r = int(rk.flat[-1])
        assert r == 11
        flat = np.ones(shape, dtype=bool)
        for i in range(10):
            v = np.moveaxis(rk, i, 0)
            np.moveaxis(flat, i, 0)[:-1] &= v[:-1] < v[1:]
        upper = {}
        # Solve B H = Z for the top column, with B_d=(-1)^d[1+...+x^d].
        for q in range(r, -1, -1):
            ids = np.flatnonzero(flat.ravel() & (rk.ravel() == q))
            n = r - q
            a = np.zeros((len(ids), n + 1), dtype=object)
            a[:, n] = (-1)**n
            for p, up in upper.items():
                d = p - q
                v = up[ids]
                if d % 2 == 0:
                    v = -v
                for shift in range(d + 1):
                    a[:, shift:shift+v.shape[1]] += v
            if n:
                assert not a[:, -1].any()
                a = a[:, :-1]
                assert np.array_equal(a, a[:, ::-1])
            if q:
                store = np.zeros(shape + (a.shape[1],), dtype=object)
                view = store.reshape(-1, a.shape[1])
                view[ids] = a
                superset_sums(store)
                upper[q] = view
        residual = [int(x) for x in a[0]]
        g = []
        for j in range(6):
            g.append(residual[j])
            for k in range(11 - 2*j):
                residual[j+k] -= g[-1] * comb(10-2*j, k)
        assert not any(residual)
        return tuple(g)
    return invert

def homogeneous_value(g, c):
    a, b = map(int, sp.fraction(c))
    return sum(v * a**i * b**(5-i) for i, v in enumerate(g))

families = []
for name, sizes, dual in [
    ("six doubled", [2]*6 + [1]*4, False),
    ("three tripled before duality", [3]*3 + [1]*7, True),
]:
    inv = make_inverter(sizes, dual)
    g0 = inv(0)
    deltas = [tuple(a-b for a, b in zip(inv(1 << j), g0)) for j in range(16)]
    groups = defaultdict(list)
    for b, d in zip(odd, deltas):
        groups[d].append(b)
    print(name, "baseline", g0, "singleton corrections indexed by original b-mask",
          list(groups.items()), flush=True)

    def predict(mask):
        return tuple(g0[i] + sum(d[i] for j, d in enumerate(deltas) if mask >> j & 1)
                     for i in range(6))

    for mask in [0xFFFF, 0x96A5]:
        assert inv(mask) == predict(mask)
    rows = {g0: (0, 1)}
    for j, d in enumerate(deltas):
        nxt = dict(rows)
        for g, (mask, count) in rows.items():
            h = tuple(a+b for a, b in zip(g, d))
            witness, old_count = nxt.get(h, (mask | (1 << j), 0))
            nxt[h] = (witness, old_count + count)
        rows = nxt
    assert sum(count for mask, count in rows.values()) == 65536
    print("distinct quintics", len(rows), "min constant, leading",
          min(g[0] for g in rows), min(g[5] for g in rows), flush=True)
    families.append((name, g0, deltas, rows, inv))

root_cache = {}
valid = True
for name, g0, deltas, rows, inv in families:
    for g, (mask, count) in rows.items():
        if g not in root_cache:
            P = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ)
            root_cache[g] = P.intervals(eps=sp.Rational(1, 10**6))
        roots = root_cache[g]
        if len(roots) != 5 or any(m != 1 or b >= 0 for (a, b), m in roots):
            P = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ)
            print("exception to simple-negative brackets", name, hex(mask), g,
                  "direct reinversion", inv(mask), "real intervals", roots,
                  "squarefree negative count",
                  P.sqf_part().count_roots(-sp.oo, 0), flush=True)
            valid = False
            break

if valid:
    pool = list(root_cache.values())
    cuts = []
    for j in range(1, 5):
        left = max(z[j-1][0][1] for z in pool)
        right = min(z[j][0][0] for z in pool)
        print("new-family pooled gap", j, "upper bound on max alpha_j", left,
              "lower bound on min alpha_(j+1)", right, flush=True)
        if left < right:
            preferred = {1: [-1], 2: [sp.Rational(-1, 2)],
                         3: [sp.Rational(-1, b) for b in [7, 9, 10]],
                         4: [sp.Rational(-1, b) for b in [35, 48, 59]]}[j]
            choices = [c for c in preferred if left < c < right]
            cuts.append(sp.Rational(choices[0]) if choices else (left + right)/2)
    for name, g0, deltas, rows, inv in families:
        for cs in dict.fromkeys([tuple(cuts)] + [
            tuple(sp.Rational(-1, b) for b in den)
            for den in [(1, 2, 7, 35), (1, 2, 9, 48), (1, 2, 10, 59)]
        ]):
            if len(cs) != 4:
                continue
            margins = []
            for j, c in enumerate(cs):
                s = (-1)**j
                v = s * homogeneous_value(g0, c) + sum(
                    min(0, s * homogeneous_value(d, c)) for d in deltas)
                assert v == min(s * homogeneous_value(g, c) for g in rows)
                margins.append(v)
            print(name, "cuts", cs, "exact worst signed numerators", margins, flush=True)
```
