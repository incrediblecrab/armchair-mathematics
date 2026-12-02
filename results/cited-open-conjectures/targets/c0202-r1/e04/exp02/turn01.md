```python
import numpy as np
from collections import Counter, defaultdict
from itertools import groupby

N, B = 53, 4096
MASK = (1 << N) - 1
U = "000011"

def rank(x):
    for k in (1, 2, 4, 8, 16, 32):
        x = x ^ (x >> k)
    return x

def gray(t):
    return t ^ (t >> 1)

def rot(x, j):
    return ((x << j) & MASK) | (x >> (N - j))

def parts(n):
    for i in range(1 << (n - 2)):
        s = "1" + format(i, f"0{n-2}b") + "1"
        if "0000" not in s:
            yield s

stats = Counter()
by_v = defaultdict(Counter)
windows = []
center_pairs = set()
longest_center = None
best_failure = None

for v in parts(5):
    if v.count("1") % 2 == 0:
        continue
    for w in parts(7):
        p = U + v + U + w + U + v + U
        assert len(p) == 41
        q = rank(int(p, 2))
        lo, hi = (q - 4) * B, (q + 5) * B
        windows.append((lo, hi))
        t = np.arange(lo, hi, dtype=np.int64)
        y = gray(t)
        assert np.all((y[4*B:5*B] >> 12) == int(p, 2))
        keep = np.ones(t.size, dtype=bool)
        for j in range(1, N):
            y = ((y << 1) & MASK) | (y >> (N - 1))
            keep &= rank(y) >= t
        r = t[keep]
        sizes = keep.reshape(9, B).sum(axis=1)
        s = Counter(windows=1, scanned=t.size, retained=r.size,
                    pairs=max(0, r.size-1), center_retained=int(sizes[4]),
                    nonempty_centers=int(sizes[4] > 0))
        left, right = r[:-1], r[1:]
        d = left ^ right
        s["nonunit_gaps"] = int(np.count_nonzero(right - left > 1))
        bad = np.flatnonzero((d & (d + 1)) != 0)
        s["display_failures"] = bad.size
        for i in bad:
            a, b = int(left[i]), int(right[i])
            x, z = gray(a), gray(b)
            h = min((x ^ rot(z, j)).bit_count() for j in range(N))
            s["graph_failures"] += int(h > 1)
            key = (h == 1, b-a, a, b, v, w)
            if best_failure is None or key < best_failure:
                best_failure = key

        for k in range(1, 9):
            edge = lo + k*B
            i = int(r.searchsorted(edge))
            central = k in (4, 5)
            s["internal_edges"] += 1
            s["central_edges"] += int(central)
            if sizes[k-1] and sizes[k]:
                s["internal_edges_both_adjacent_blocks"] += 1
                s["central_edges_both_adjacent_blocks"] += int(central)
            if 0 < i < r.size:
                a, b = int(r[i-1]), int(r[i])
                s["internal_edges_bracketed_in_scan"] += 1
                if central:
                    s["central_edges_bracketed_in_scan"] += 1
                    s["central_edges_nonunit_gap"] += int(b-a > 1)
                    center_pairs.add((a, b))
                    item = (b-a, a, b, v, w, edge)
                    if longest_center is None or item > longest_center:
                        longest_center = item
        stats.update(s)
        by_v[v].update(s)

ordered = sorted(windows)
print("disjoint scans:", all(h <= l for (_, h), (l, _) in zip(ordered, ordered[1:])))
print("totals:", dict(sorted(stats.items())))
print("distinct pairs crossing central edges:", len(center_pairs))
for v, s in sorted(by_v.items()):
    print("V, windows, nonempty centers, center minima, bracketed central edges:",
          v, s["windows"], s["nonempty_centers"], s["center_retained"],
          s["central_edges_bracketed_in_scan"])
print("largest central b-a (b-a,a,b,V,W,edge):", longest_center)
print("graph failures:", stats["graph_failures"])

if best_failure is not None:
    _, gap, a, b, v, w = best_failure
    x, z = gray(a), gray(b)
    ar = [rank(rot(x, j)) for j in range(N)]
    br = [rank(rot(z, j)) for j in range(N)]
    hd = [(x ^ rot(z, j)).bit_count() for j in range(N)]
    assert min(ar) == a and min(br) == b and hd[0] > 1
    print("WITNESS V,W,a,b,x,z:", v, w, a, b, f"{x:053b}", f"{z:053b}")
    print("left-rotation ranks of x:", ar)
    print("left-rotation ranks of z:", br)
    print("Hamming distances x to left rotations of z:", hd)
    skipped = np.arange(a+1, b, dtype=np.int64)
    first = np.zeros(skipped.size, dtype=np.uint8)
    for j in range(1, N):
        improves = rank(rot(gray(skipped), j)) < skipped
        first[(first == 0) & improves] = j
    assert np.all(first != 0)
    print("improving left shifts for ranks a+1 through b-1, (shift,run length):",
          [(int(j), sum(1 for _ in run)) for j, run in groupby(first)])
```
