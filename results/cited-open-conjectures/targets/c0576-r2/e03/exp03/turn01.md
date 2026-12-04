```python
from itertools import combinations, product
from functools import lru_cache
import gzip
import tempfile
import numpy as np

def bits(xs):
    return sum(1 << x for x in xs)

def inside(f, h):
    return (f & h) == f

legs = [3 << (2*i) for i in range(4)]
fixed = [legs[i] | legs[j] for i, j in combinations(range(4), 2)
         if (i, j) != (2, 3)]
words = [s for s in product(range(2), repeat=4) if sum(s) % 2 == 0]
U = [bits(2*i + s[i] for i in range(4)) for s in words]
assert all((f & g).bit_count() <= 2 for f, g in combinations(fixed + U, 2))
pairs = [bits(p) for p in combinations(range(8), 2)]
triples = [bits(t) for t in combinations(range(8), 3)]
base = fixed + [t for t in triples if not any(inside(t, h) for h in fixed)]
planes = base + U
inc = np.array([[int(inside(l, h)) for l in pairs] for h in planes], dtype=np.int64)
base_on = np.array([int(h in base) for h in planes], dtype=np.int64)
delta = np.array([[int(h == t) - int(h.bit_count() == 3 and inside(h, t))
                   for h in planes] for t in U], dtype=np.int64)
maskbits = (np.arange(256)[:, None] >> np.arange(8)) & 1
on = base_on + maskbits @ delta
assert np.all((on == 0) | (on == 1)) and np.all(delta.sum(axis=1) == -3)
k0 = base_on @ inc
dk = delta @ inc
k = k0 + maskbits @ dk
plane_vertices = [[i for i in range(8) if h & (1 << i)] for h in planes]
plane_pairs = [[pairs.index(bits(p)) for p in combinations(vs, 2)]
               for vs in plane_vertices]

def compositions(total, n):
    if n == 1:
        yield (total,)
    else:
        for i in range(total + 1):
            for tail in compositions(total-i, n-1):
                yield (i,) + tail

@lru_cache(None)
def least_plane(weights):
    n = 3 if len(weights) == 3 else 4
    edges = list(combinations(range(n), 2))
    # Point-start intervals force every star bound. The empty-start
    # interval forces the sum of the heights on any two disjoint edges.
    lo = max(sum(w for e, w in zip(edges, weights) if i in e) for i in range(n))
    for j, e in enumerate(edges):
        for f, w in zip(edges[j+1:], weights[j+1:]):
            if set(e).isdisjoint(f):
                lo = max(lo, weights[j] + w)
    # Prove attainability at that very lower bound with exact half-masses.
    assert any(all(x[i]+x[j] >= 2*w for (i, j), w in zip(edges, weights))
               for x in compositions(2*lo, n))
    return lo

def C2(x):
    return x*(x-1)//2

def C3(x):
    return x*(x-1)*(x-2)//6

stats = np.zeros((8, 6), dtype=np.int64)
mins = [[None, None] for _ in range(8)]
examples = {}
survivors = []
single = np.array([1 << j for j in range(8)])
for u, v, w in product(range(4), repeat=3):
    c = np.array([w if inside(l, U[0]) and inside(l, U[1]) else
                  u if inside(l, U[0]) else v if inside(l, U[1]) else 0
                  for l in pairs], dtype=np.int64)
    bmin = np.array([least_plane(tuple(map(int, c[idx]))) for idx in plane_pairs])
    for extra in range(3):
        b = bmin.copy()
        b[len(base):] += extra
        B0 = (base_on*b) @ inc
        dB = (delta*b) @ inc
        B = B0 + maskbits @ dB
        maxb = (on*b).max(axis=1)
        need_by_line = B - (k-1)*c
        need = need_by_line.max(axis=1)
        dv = -(delta @ (b**3)) + 3*(dB @ (c**2)) - 2*(dk @ (c**3))
        dq = -(delta @ C3(b)) + dB @ C2(c) - 2*(dk @ C3(c+1))
        if u == v == w == 1 and extra == 0:
            assert list(zip(dv[:2], dq[:2])) == [(-1, -1), (-1, -1)]
        for a in range(5, 13):
            V0 = a**3 - base_on @ (b**3) - 3*((a-B0) @ (c**2)) - 2*((k0-1) @ (c**3))
            Q0 = C3(a-1) - base_on @ C3(b) + (1-a+B0) @ C2(c) - 2*((k0-1) @ C3(c+1))
            V = V0 + maskbits @ dv
            Q = Q0 + maskbits @ dq
            gap = a-maxb >= 3
            vol = gap & (V > 0)
            bad = vol & (Q < 0)
            line = need <= a
            no_single = not (bad[0] or np.any(bad[single]))
            stats[a-5] += [gap.sum(), vol.sum(), bad.sum(), bad.sum()*int(no_single),
                           (vol & line).sum(), (bad & line).sum()]
            for j, ok in enumerate((vol, vol & line)):
                if ok.any():
                    val = int(Q[ok].min())
                    prev = mins[a-5][j]
                    mins[a-5][j] = val if prev is None else min(prev, val)
            for m in np.flatnonzero(bad):
                row = (a, u, v, w, extra, int(m), int(V[m]), int(Q[m]))
                if line[m]:
                    survivors.append(row)
                for key, cond in (("negative", True), ("no_single", no_single),
                                  ("line_survivor", line[m])):
                    if cond:
                        l = int(need_by_line[m].argmax())
                        record = (int(max(0, need[m]-a)), int(m).bit_count(), row,
                                  pairs[l], int(B[m,l]), int(k[m,l]), int(c[l]), int(need[m]))
                        if key not in examples or record < examples[key]:
                            examples[key] = record

print("Transversal mask bit order:", ["".join(map(str, s)) for s in words])
print("Counts include labeled (u,v,w,extra,mask) tuples, even when extra is unused.")
print("a : gap, positive V, negative among those, negative with neither base nor any single qualifying,",
      "positive V passing line cuts, negative passing line cuts ; min Q before/after line cuts")
for a, st, mn in zip(range(5, 13), stats, mins):
    print(a, list(map(int, st)), mn)
print("totals", stats.sum(axis=0).tolist())
print("Examples: (line deficit, mask popcount, (a,u,v,w,extra,mask,V,Q),",
      "worst pair bitset, B, k, c, required a)")
print(examples)
if survivors:
    with tempfile.NamedTemporaryFile(prefix="vamos_upper_", suffix=".csv.gz", delete=False) as f:
        path = f.name
        with gzip.open(f, "wt") as out:
            for row in survivors:
                out.write(",".join(map(str, row)) + "\n")
    print("Line survivors for exact remaining upper-interval LPs:", len(survivors), path)
    print("First five:", survivors[:5])
```
