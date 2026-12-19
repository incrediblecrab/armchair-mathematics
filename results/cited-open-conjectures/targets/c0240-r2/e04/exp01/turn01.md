```python
import math
import os
import tempfile
import time
import numpy as np

start = time.monotonic()
n = 29
U = (1 << n) - 1
pc = np.array([i.bit_count() for i in range(1 << 15)], dtype=np.uint8)

def pop(x):
    return pc[x & 32767] + pc[x >> 15]

def subset_sums(values):
    a = np.zeros(1 << len(values), dtype=np.uint32)
    for j, v in enumerate(values):
        h = 1 << j
        a[h:2*h] = a[:h] + v
    return a

# Each translation orbit has one zero-sum representative, since 0 < c < 29.
# Keep the least integer mask among its 28 multiplicative images.
lo = subset_sums(list(range(14))) % n
hi = subset_sums(list(range(14, n))) % n
maps = [(subset_sums([1 << (a*i % n) for i in range(14)]),
         subset_sums([1 << (a*i % n) for i in range(14, n)]))
        for a in range(2, n)]
parts = []
for s in range(n):
    l = np.flatnonzero(lo == s).astype(np.uint32)
    h = np.flatnonzero(hi == (-s) % n).astype(np.uint32)
    x = (l[:, None] | (h[None, :] << 14)).ravel()
    c = pop(x)
    x = x[(c >= 10) & (c <= 25)]
    for ml, mh in maps:
        x = x[x <= (ml[x & 16383] | mh[x >> 14])]
    parts.append(x)
reps = np.concatenate(parts)
sizes = pop(reps)

def orbit_count(c):
    terms = math.comb(n, c) // n
    for a in range(2, n):
        d = next(k for k in range(1, n) if pow(a, k, n) == 1)
        for e in (0, 1):
            if (c-e) % d == 0:
                terms += math.comb(28//d, (c-e)//d)
    assert terms % 28 == 0
    return terms // 28

choose = np.array([[math.comb(j, k) if k <= j else 0 for k in range(30)]
                   for j in range(30)], dtype=np.int64)
queue = []
print("c : affine classes, pass first moment, pass levelwise bound", flush=True)
for c in range(10, 26):
    x = reps[sizes == c]
    assert len(x) == orbit_count(c)
    overlaps = np.column_stack([
        pop(x & (((x << t) & U) | (x >> (n-t)))) for t in range(1, 15)
    ])
    # M = sum_{H subset C} (|W(H)|-1). Differences t and -t have equal overlap.
    moment = 2 * np.left_shift(np.int64(1), overlaps.astype(np.int64)).sum(axis=1)
    keep = 3*moment > 2*(1 << c)
    y, ov = x[keep], overlaps[keep]
    ranks = np.zeros(len(y), dtype=np.uint32)
    if len(y):
        profiles, inv = np.unique(np.sort(ov, axis=1), axis=0, return_inverse=True)
        for i, p in enumerate(profiles):
            mk = 2*choose[p, :c+1].sum(axis=0)
            bits = 0
            for r in range(3, c+1):
                # Upper bound on eligible k-holes inside one star.
                tk = np.minimum(choose[c, :c+1], mk // (r-1))
                # The anchor's r stars cover I; globally each eligible hole
                # is counted by at least r of the 29 stars.
                uk = np.minimum(np.minimum(r*tk, 29*tk//r), choose[29, :c+1])
                if int(uk.sum()) > (1 << c):
                    bits |= 1 << r
            if bits:
                ranks[inv == i] = bits
    queue.extend((c, int(m), int(b)) for m, b in zip(y, ranks) if b)
    print(c, len(x), len(y), np.count_nonzero(ranks), flush=True)

def subset_ands(values):
    a = np.full(1 << len(values), U, dtype=np.uint32)
    for j, v in enumerate(values):
        h = 1 << j
        a[h:2*h] = a[:h] & v
    return a

def exact_hist(m):
    pts = [i for i in range(n) if m >> i & 1]
    w = [sum(1 << ((i-j) % n) for j in pts) for i in pts]
    cut = len(w)//2
    a, b = subset_ands(w[:cut]), subset_ands(w[cut:])
    hist = np.zeros(30, dtype=np.int64)
    stride = max(1, (1 << 18)//len(b))
    for j in range(0, len(a), stride):
        counts = pop(a[j:j+stride, None] & b[None, :])
        hist += np.bincount(counts.ravel(), minlength=30)
    assert hist[0] == 0 and hist.sum() == 1 << len(pts) and hist[29] == 1
    return hist

# Complete inexpensive cases first. Keep exact survivors distinct from untested cases.
queue.sort()
done, pending, survivors, examples = {}, [], [], {}
for idx, (c, m, ranks) in enumerate(queue):
    if time.monotonic() - start > 225:
        pending = queue[idx:]
        break
    hist = exact_hist(m)
    T = hist[::-1].cumsum()[::-1]
    possible = [r for r in range(3, c+1) if ranks >> r & 1 and hist[r]
                and r*int(T[r]) > 1 << c and 29*int(T[r])//r > 1 << c]
    done[c] = done.get(c, 0) + 1
    if possible:
        survivors.append((c, m, sum(1 << r for r in possible)))
        if c not in examples:
            examples[c] = (m, [(r, int(T[r])) for r in possible])

print("exact T_r scans by c:", done)
print("exact-screen survivors by c:",
      {c: sum(v[0] == c for v in survivors) for c in sorted(done)})
print("first surviving mask and (r,T_r) by c:", examples)
print("untested after levelwise screen:", len(pending))
fd, path = tempfile.mkstemp(prefix="translate29_", suffix=".npz")
os.close(fd)
np.savez(path,
         survivors=np.array(survivors, dtype=np.int64).reshape(-1, 3),
         pending=np.array(pending, dtype=np.int64).reshape(-1, 3))
print("checkpoint:", path, "elapsed seconds:", round(time.monotonic()-start, 1))
```
