```python
import itertools, json, os, tempfile, time
import numpy as np

# Bit x of a mask is the output bit at input x, with coordinate i at bit i of x.
# Classify cubic tables modulo input permutations, input flips and output negation.
U = np.uint64
def orbit(a, n):
    N = 1 << n
    full = (1 << N) - 1
    v = np.array([a, a ^ full], dtype=U)
    for i in range(n):
        low = sum(1 << x for x in range(N) if not (x >> i) & 1)
        h = U(1 << i)
        w = ((v & U(low)) << h) | ((v >> h) & U(low))
        u = np.concatenate((v, w))
        parts = [u]
        for j in range(i):
            mask = sum(1 << x for x in range(N)
                       if not (x >> i) & 1 and (x >> j) & 1)
            t = U((1 << i) - (1 << j))
            delta = (u ^ (u >> t)) & U(mask)
            parts.append(u ^ delta ^ (delta << t))
        v = np.unique(np.concatenate(parts))
    return v

def topkey(v, n):
    # Signed third mixed differences of the 0/1 table, shifted into base-9 digits.
    key = np.zeros(len(v), dtype=np.int64)
    for tri in itertools.combinations(range(n), 3):
        diff = np.zeros(len(v), dtype=np.int64)
        for k in range(4):
            for sub in itertools.combinations(tri, k):
                x = sum(1 << j for j in sub)
                b = ((v >> U(x)) & U(1)).astype(np.int64)
                diff += (-1)**(3-k) * b
        key = 9*key + diff + 4
    return key

catalog = [[0]]
tables = np.array([0, 1], dtype=U)
start = time.monotonic()
for n in range(1, 7):
    N = 1 << (n-1)
    loMask = U((1 << N)-1)
    prev = np.array(catalog[-1], dtype=U)
    keys = topkey(tables, n-1)
    order = np.argsort(keys)
    keys, tabs = keys[order], tables[order]
    seen, reps, chunks = set(), [], []
    total = 0
    for u, key in zip(prev.tolist(), topkey(prev, n-1)):
        lo, hi = np.searchsorted(keys, key), np.searchsorted(keys, key, side="right")
        # A joined table is cubic iff its cubic-degree slices have equal topkey:
        # F(y,b)=F0(y)+b*(F1(y)-F0(y)).
        for v in tabs[lo:hi].tolist():
            a = u | (v << N)
            if a in seen:
                continue
            orb = orbit(a, n)
            reps.append(int(orb[0]))
            total += len(orb)
            seen.update(orb[np.isin(orb & loMask, prev)].tolist())
            if n < 6:
                chunks.append(orb)
    if n < 6:
        tables = np.concatenate(chunks)
        assert len(np.unique(tables)) == total
    catalog.append(sorted(reps))
    print("arity", n, "classes", len(reps), "tables", total,
          "seconds", round(time.monotonic()-start, 2), flush=True)

with tempfile.NamedTemporaryFile(mode="w", prefix="mixed_tree_cubics_", suffix=".json",
                                 dir=".", delete=False) as out:
    json.dump(catalog, out)
    print("catalog:", os.path.basename(out.name))
```
