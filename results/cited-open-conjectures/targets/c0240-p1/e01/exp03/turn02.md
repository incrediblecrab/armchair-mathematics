```python
from collections import Counter, defaultdict
from math import comb

def necklaces(n):
    a = [0] * (n + 1)
    def visit(i, p, mask):
        if i > n:
            if n % p == 0:
                yield mask
            return
        a[i] = a[i-p]
        yield from visit(i+1, p, mask | (a[i] << (i-1)))
        if not a[i-p]:
            a[i] = 1
            yield from visit(i+1, i, mask | (1 << (i-1)))
    yield from visit(1, 1, 0)

def points(mask):
    return [i for i in range(mask.bit_length()) if (mask >> i) & 1]

def search():
    total = Counter()
    sharp = {}
    max_ratio = None
    for n in range(2, 24):
        full = (1 << n) - 1
        counts = Counter()
        for b in necklaces(n):
            if b == 0 or b == full:
                continue
            b1 = ((b << 1) & full) | (b >> (n-1))
            c, u = b & b1, b | b1
            x, y = u ^ b, u ^ b1
            k = x.bit_count()
            # At |R|+|Q|=k, the intersection has size |B|. A nonedge
            # is therefore exactly one translate z with c <= z <= u.
            active = set()
            z = b
            for _ in range(n):
                if z & c == c and not z & ~u:
                    active.add(z)
                z = ((z << 1) & full) | (z >> (n-1))
            assert {b, b1} <= active
            if len(active) > 2*k:
                print("active-shift bound failed:", n, points(b), k, len(active))
                return
            layers = defaultdict(list)
            for z in active - {b, b1}:
                r, s = b1 & ~z, z & ~b1   # Q = Y minus S
                j = r.bit_count()
                assert 0 < j < k and s.bit_count() == j
                assert not (r & ~x or s & ~y)
                layers[j].append((r, s))
            for j, cells in layers.items():
                m, d = comb(k, j), len(cells)
                rowmax = max(Counter(r for r, s in cells).values())
                colmax = max(Counter(s for r, s in cells).values())
                if j == 1 or j == k-1:
                    if max(rowmax, colmax) > 1:
                        print("one-swap partial matching failed:", n, points(b), k, j, cells)
                        return
                else:
                    if max_ratio is None or d*max_ratio[1] > m*max_ratio[0]:
                        max_ratio = (d, m, n, k, j, points(b))
                # K_{m,m} with <=m edges missing still has a perfect
                # matching unless an entire row or column is missing:
                # a Hall obstruction deletes an a-by-(m+1-a) rectangle.
                if d > m or max(rowmax, colmax) == m:
                    print("layer certificate inconclusive:", n, points(b), k, j,
                          "missing", d, "side", m, "max degrees", rowmax, colmax)
                    return
                if d == m:
                    counts["tight_layers"] += 1
                    sharp.setdefault((k,j), (n, points(b)))
            counts["certified"] += 1
            if k >= 2 and len(active) == 2*k:
                counts["active_bound_tight"] += 1
        total.update(counts)
        print(n, dict(counts), flush=True)
    print("TOTAL", dict(total))
    print("largest interior-layer missing fraction (d,m,n,k,j,B):", max_ratio)
    print("first tight-layer examples by (k,j):", sorted(sharp.items()))
    print("All complementary-size layers have perfect matchings; full masks pair together.")

search()
```
