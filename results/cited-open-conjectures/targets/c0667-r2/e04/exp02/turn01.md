```python
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt
from pathlib import Path
import gzip, json, tempfile

# Enumerate free trees by their unique centroid or unordered centroid edge.
# M is the matching generating polynomial evaluated at BASE; F forbids
# matching the root. No digit carries: a tree here has at most 17 edges.
BASE = 1 << 20
sizes, rooted_M, rooted_F, rooted_code = [], [], [], []

def branches(total, end):
    if total == 0:
        yield ()
        return
    for i in range(bisect_right(sizes, total, 0, end)):
        for rest in branches(total - sizes[i], i + 1):
            yield (i,) + rest

def at_root(ids):
    M = F = 1
    for i in ids:
        C, D = rooted_M[i], rooted_F[i]
        M, F = M*C + BASE*F*D, F*C
    return M, F

def root_code(ids):
    return '(' + ''.join(rooted_code[i] for i in ids) + ')'

for h in range(1, 10):
    batch = list(branches(h - 1, len(sizes)))
    for ids in batch:
        M, F = at_root(ids)
        sizes.append(h)
        rooted_M.append(M)
        rooted_F.append(F)
        rooted_code.append(root_code(ids))
assert list(Counter(sizes).values()) == [1, 1, 2, 4, 9, 20, 48, 115, 286]

def free_trees(h):
    for ids in branches(h - 1, bisect_right(sizes, (h - 1)//2)):
        yield at_root(ids)[0], ids, None
    if not h % 2:
        start, end = bisect_right(sizes, h//2 - 1), bisect_right(sizes, h//2)
        for i in range(start, end):
            for j in range(i, end):
                yield rooted_M[i]*rooted_M[j] + BASE*rooted_F[i]*rooted_F[j], i, j

def cmp_radius_sq(P, a, b=1):
    # P has all roots real. Its largest root is <= a/b iff the Taylor
    # coefficients there are all nonnegative. Synthetic division computes
    # their signs after the substitution y -> y/b.
    q = [c * b**j for j, c in enumerate(P)]
    equal = False
    while len(q) > 1:
        for j in range(1, len(q)):
            q[j] += a*q[j-1]
        z = q.pop()
        if z < 0:
            return 1
        if len(q) == len(P)-1:
            equal = z == 0
    return 0 if equal else -1

def cmp_band_end(P, m, n, sign):
    S = 1 << 32
    while True:
        t = isqrt(m*S*S)
        u = t + (t*t != m*S*S)
        offset = sign * (S >> (n-12))
        low = cmp_radius_sq(P, (t+offset)**2, S*S)
        if t == u:
            return low
        high = cmp_radius_sq(P, (u+offset)**2, S*S)
        if low == high:
            return low
        S <<= 16

hits = defaultdict(list)
totals = []
for h in range(6, 19):
    orders = {m: [n for n in (22, 23, 24) if m+1 <= h <= n-m-1]
              for m in range(5, 12)}

    @lru_cache(None)
    def classify(M):
        # chi(x) = x^(h mod 2) P(x^2), by the matching expansion.
        P = tuple((-1)**j * ((M >> (20*j)) % BASE) for j in range(h//2+1))
        out = []
        for m, ns in orders.items():
            if not ns:
                continue
            side = cmp_radius_sq(P, m)
            # Every required squared-radius band lies strictly inside m +/- 1/128.
            if side and side*cmp_radius_sq(P, 128*m + side, 128) >= 0:
                continue
            for n in ns:
                if side == 0 or side*cmp_band_end(P, m, n, side) < 0:
                    out.append((n, m, side))
        return out

    count = 0
    for M, left, right in free_trees(h):
        count += 1
        keys = classify(M)
        if keys:
            code = (root_code(left) if right is None else
                    rooted_code[left][:-1] + rooted_code[right] + ')')
            for n, m, side in keys:
                hits[n,m,side].append(code)
    totals.append(count)
    classify.cache_clear()

assert totals == [6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867]
control = '(' + ('(' + '()'*3 + ')')*2 + ')'
print("unrooted totals, orders 6..18:", totals)
print("n m | strict-below exact strict-above | order-compatible pairs")
for n in (22, 23, 24):
    assert control in hits[n,5,0]
    for m in range(5, n//2):
        A, E, B = (Counter(len(s)//2 for s in hits[n,m,d]) for d in (-1,0,1))
        pairs = sum(c*(E[n-h]+B[n-h]) for h,c in A.items())
        print(n, m, "|", sum(A.values()), sum(E.values()), sum(B.values()), "|", pairs)

out = Path(tempfile.mkdtemp(prefix="mixed-floor-")) / "halves.json.gz"
with gzip.open(out, "wt", encoding="ascii") as f:
    json.dump([[n,m,d,ss] for (n,m,d),ss in sorted(hits.items()) if ss], f)
print("exact-band halves:", out)
```
