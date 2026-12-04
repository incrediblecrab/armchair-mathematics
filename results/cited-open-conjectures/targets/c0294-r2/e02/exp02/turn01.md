```python
from itertools import combinations, product
import numpy as np

edges = list(combinations(range(5), 2))
edge_bit = {e: 1 << t for t, e in enumerate(edges)}
neighbors = [[j for j in range(5) if j != i] for i in range(5)]
orders = ("0123", "0132", "0213", "0123")
pairs = list(combinations(range(4), 2))
U = (np.array(list(product(pairs, repeat=5))) + 4*np.arange(5)[:, None]).reshape(-1, 10)
assert U.shape == (7776, 10)

def shifts(phase, mask):
    return tuple(2*int(bool(mask & edge_bit[i, j])) + phase*((i+j) % 2)
                 for i, j in edges)

def adjacency(phase, mask):
    A = np.zeros((20, 20), dtype=np.uint8)
    for (i, j), s in zip(edges, shifts(phase, mask)):
        left = orders[neighbors[i].index(j)]
        right = orders[neighbors[j].index(i)]
        for p, a in enumerate(left):
            for q, b in enumerate(right):
                x, y = 4*i + int(a), 4*j + int(b)
                forward = (q-p-s) % 4 < 2
                A[x, y], A[y, x] = forward, not forward
    assert (A.sum(axis=0) == 8).all() and (A.sum(axis=1) == 8).all()
    return A

def cycle(A, vertices):
    def extend(path, unused):
        if not unused:
            return path if A[path[-1], path[0]] else None
        for v in unused:
            if A[path[-1], v]:
                result = extend(path + [v], [w for w in unused if w != v])
                if result is not None:
                    return result
    return extend(vertices[:1], vertices[1:])

for phase in (0, 1):
    base = adjacency(phase, 0)
    tables, incident = [], []
    for i, js in enumerate(neighbors):
        bits = [edge_bit[tuple(sorted((i, j)))] for j in js]
        incident.append(sum(bits))
        x = U[:, 2*i:2*i+2]
        contributions = []
        for j in js:
            y = U[:, 2*j:2*j+2]
            contributions.append(base[x[:, :, None], y[:, None, :]].sum(axis=2, dtype=np.int16))
        table = {}
        for flags in product((0, 1), repeat=4):
            # Adding 2 to a shift reverses that block, replacing d by 2-d.
            d = sum(2-v if f else v for f, v in zip(flags, contributions))
            good = ((d >= 3) & (d <= 5)).all(axis=1)
            key = sum(b*f for b, f in zip(bits, flags))
            table[key] = int.from_bytes(np.packbits(good, bitorder="little").tobytes(), "little")
        tables.append(table)

    counts = []
    for mask in range(1024):
        good = (1 << len(U)) - 1
        for i in range(5):
            good &= tables[i][mask & incident[i]]
        counts.append(good.bit_count())
    assert counts == counts[::-1]  # Reversal of all arcs preserves the filter.
    lo, hi = min(counts), max(counts)
    print("phase", phase, "min", lo, "min multiplicity", counts.count(lo),
          "max", hi, "max multiplicity", counts.count(hi), "sum", sum(counts),
          "zero masks", [m for m, n in enumerate(counts) if n == 0])

    for m in sorted({0, counts.index(lo), counts.index(hi)}):
        A = adjacency(phase, m)
        induced = A[U[:, :, None], U[:, None, :]]
        dout, din = induced.sum(axis=2), induced.sum(axis=1)
        assert np.all(dout + din == 8)
        valid = np.minimum(dout, din).min(axis=1) >= 3
        assert np.count_nonzero(valid) == counts[m]
        if m == counts.index(lo):
            print("first minimizing mask", m, "shifts in lexicographic edge order", shifts(phase, m))
            if lo:
                t = int(np.flatnonzero(valid)[0])
                path = cycle(A, U[t].tolist())
                assert path is not None and len(set(path)) == 10
                print("U (vertex = 4*class + label)", U[t].tolist(),
                      "outdegrees", dout[t].tolist(), "cycle", path + path[:1])
```
