```python
import numpy as np
from collections import Counter

n, B, k = 53, "0001", 12
M = (1 << n) - 1

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    for d in (1, 2, 4, 8, 16, 32):
        x = x ^ (x >> d)
    return x

def rot(x, j):
    return ((x << j) & M) | (x >> (n - j))

def C(x):
    return min(rank(rot(x, j)) for j in range(n))

def blocks(length):
    return [s for a in range(1 << (length - 2))
            if "000" not in (s := "1" + format(a, f"0{length-2}b") + "1")]

Us = [u for u in blocks(7) if u.count("1") % 2 == 0]
Vs = blocks(11)
# Zero-based offsets of the final B and the final BUB, respectively.
shifts = [37, 26] + [j for j in range(1, n) if j not in (37, 26)]
lo = np.arange(1 << k, dtype=np.uint64)
# Gray encoding, rotation, and prefix parity are all XOR-linear.
low_ranks = np.stack([rank(rot(gray(lo), j)) for j in shifts])

count = Counter()
selected = []
examples = {}
maxgap = None

for u in Us:
    for v in Vs:
        P = B + u + B + v + B + u + B
        assert len(P) == 41 and P[37:] == B and P[26:] == B + u + B
        base = rank(int(P, 2)) << k
        ts = base + lo
        hi = np.array([rank(rot(gray(base), j)) for j in shifts],
                      dtype=np.uint64)
        veto = (hi[:, None] ^ low_ranks) < ts
        a, b = veto[:2]
        rest_ok = ~veto[2:].any(axis=0)
        ids = np.flatnonzero(rest_ok & ~a & ~b)
        a_only, b_only = a & ~b, b & ~a
        dual = bool(a_only.any() and b_only.any())
        strict = bool((a_only & rest_ok).any() and (b_only & rest_ok).any())

        count["cylinders"] += 1
        count["ranks_scanned"] += len(ts)
        count["dual_including_empty"] += dual
        if not len(ids):
            continue
        count["occupied"] += 1
        count["occupied_dual"] += dual
        count["occupied_strict_dual"] += strict
        count["survivors"] += len(ids)
        count["internal_edges"] += len(ids) - 1
        if dual:
            count["internal_edges_in_dual"] += len(ids) - 1
            if len(selected) < 16:
                selected.append((u, v, base + int(ids[0]), base + int(ids[-1])))
            if "veto_witness" not in examples:
                offsets = [int(np.flatnonzero(z)[0]) for z in (a_only, b_only)]
                examples["veto_witness"] = (u, v, [
                    (t, rank(rot(gray(t), 37)), rank(rot(gray(t), 26)))
                    for t in (base + i for i in offsets)
                ])

        if len(ids) < 2:
            continue
        rs = ts[ids]
        gaps = np.diff(ids)
        count["internal_edges_skipping_ranks"] += int(np.count_nonzero(gaps > 1))
        i = int(gaps.argmax())
        if maxgap is None or int(gaps[i]) > maxgap[0]:
            r, s = int(rs[i]), int(rs[i + 1])
            maxgap = (s - r, u, v, r, s, gray(r) ^ gray(s))

        delta = gray(rs[:-1]) ^ gray(rs[1:])
        for i in np.flatnonzero((delta & (delta - 1)) != 0):
            r, s = int(rs[i]), int(rs[i + 1])
            x, y = gray(r), gray(s)
            h = (x ^ y).bit_count()
            q = min((x ^ rot(y, j)).bit_count() for j in range(n))
            count["first_word_failures"] += 1
            count["Q_failures"] += int(q > 1)
            for label in (["first_word_failure", "Q_failure"] if q > 1
                          else ["first_word_failure"]):
                if label not in examples:
                    assert C(x) == r and C(y) == s
                    assert all(C(gray(t)) < t for t in range(r + 1, s))
                    examples[label] = (u, v, r, s, f"{x:053b}", f"{y:053b}", h, q)

assert count["internal_edges"] == count["survivors"] - count["occupied"]
print("U,V counts:", len(Us), len(Vs))
for key in ("cylinders", "ranks_scanned", "occupied", "dual_including_empty",
            "occupied_dual", "occupied_strict_dual", "survivors", "internal_edges",
            "internal_edges_in_dual", "internal_edges_skipping_ranks",
            "first_word_failures", "Q_failures"):
    print(key, count[key])
print("largest internal gap (s-r,U,V,r,s,Gray XOR):", maxgap)
print("examples:", examples)
print("first 16 qualifying cylinders (U,V,first,last), for H boundary queries:")
for row in selected:
    print(row)
```
