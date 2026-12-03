```python
from itertools import permutations, product
from functools import lru_cache
import numpy as np

# Dummy arguments let four-input tables include every smaller nonconstant gate.
n = 4
bits = range(n)
xs = range(16)
perms = [[sum(((x >> i) & 1) << p[i] for i in bits) for x in xs]
         for p in permutations(bits)]
seen = set()
gates = []
for g in range(2, 1 << 16, 2):
    if g in seen:
        continue
    ones = [x for x in xs if (g >> x) & 1]
    seen.update(sum(1 << p[x] for x in ones) for p in perms)
    mins = tuple(x for x in ones if not any(y != x and y & x == y for y in ones))
    rows = [[], []]
    for x in xs:
        v = (g >> x) & 1
        d = sum(1 << i for i in bits if ((g >> (x ^ (1 << i))) & 1) != v)
        if d:
            rows[v].append((d & ~x, d & x))
    gates.append((g, mins, tuple(map(tuple, rows))))
print("nonconstant gate orbits:", len(gates))

@lru_cache(None)
def pack(mins, caps):
    best = 0
    for m in mins:
        if all(caps[i] for i in bits if m >> i & 1):
            rest = tuple(caps[i] - ((m >> i) & 1) for i in bits)
            best = max(best, 1 + pack(mins, rest))
    return best

def extend(front):
    children = list(product(front, repeat=4))
    A, B, T = np.array(children, dtype=np.int32).transpose(2, 1, 0)
    caps, ix = np.unique(T.T, axis=0, return_inverse=True)
    caps = [tuple(map(int, c)) for c in caps]
    loads = {}
    for z in xs:
        for o in xs:
            if z & o == 0:
                loads[z, o] = (sum((A[i] for i in bits if z >> i & 1),
                                    np.zeros(len(children), dtype=np.int32)) +
                               sum(B[i] for i in bits if o >> i & 1))
    packs = {}
    best = {}
    hits = [None, None]
    limits = [0, 0, 0]
    for g, mins, rows in gates:
        a, b = (np.maximum.reduce([loads[r] for r in side]) for side in rows)
        if mins not in packs:
            packs[mins] = np.array([pack(mins, c) for c in caps], dtype=np.int32)[ix]
        t = packs[mins]
        for j, v in enumerate((a, b, t)):
            limits[j] = max(limits[j], int(v.max()))
        for j, bound in enumerate((np.maximum(a, b)**2, a*b)):
            bad = np.flatnonzero(t > bound)
            if hits[j] is None and len(bad):
                k = bad[0]
                hits[j] = (hex(g), children[k], tuple(map(int, (a[k], b[k], t[k]))))
        # One witness per triple; retain only the largest t for fixed (a,b).
        radix = int(max(a.max(), b.max(), t.max())) + 1
        codes, inds = np.unique((a*radix+b)*radix+t, return_index=True)
        for code, k in zip(codes.tolist(), inds.tolist()):
            ab, v = divmod(code, radix)
            key = divmod(ab, radix)
            if key not in best or v > best[key][0]:
                best[key] = (v, (g, children[k]))
    kept = {}
    for (a,b), (t,w) in sorted(best.items()):
        if not any(c <= a and d <= b and u >= t for c,d,u in kept):
            kept[a,b,t] = w
    return kept, hits, limits, len(children)*len(gates)

front = {(1,1,1): "identity"}
witnesses = [front]
for depth in (1,2):
    front, hits, limits, count = extend(front)
    witnesses.append(front)
    print("depth", depth, "representative compositions", count, "maxima", limits,
          "unit-square/product hits", hits, "frontier size", len(front))
    print(sorted(front))
```
