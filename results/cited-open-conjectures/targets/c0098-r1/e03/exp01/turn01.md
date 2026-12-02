```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache

p = 17
inv = [0] + [pow(x, -1, p) for x in range(1, p)]
horizontal = 1 << p
low = horizontal - 1
e2 = p
D = []
for q in range(p*p):
    x, y = q % p, q // p
    D.append([
        (horizontal if x != t % p else 0) if y == t // p
        else 1 << ((x - t % p) * inv[(y - t // p) % p] % p)
        for t in range(p*p)
    ])

def axes(k):
    for tail in combinations(range(2, p), k-2):
        A = (0, 1) + tail
        if A == min(tuple(sorted((x-a)*inv[(b-a) % p] % p for x in A))
                    for a, b in permutations(A, 2)):
            yield A

def planar_profiles(A):
    k = len(A)
    base = [0]*(p*p)
    for q in range(p, p*p):
        # Distinct slopes from q to the axis points.
        base[q] = sum(D[q][t] for t in A)
    seed = base[e2]
    free = [1 << i for i in range(p) if not (seed >> i) & 1]
    pool = [(q, base[q] | (D[q][e2] & low))
            for q in range(p, p*p) if q != e2]
    hist = Counter()
    # H is the exact set of nonaxial planar directions, not a padded set.
    for h in range(k, 9):
        max_s = 16-k-h  # One external point costs k+s further directions.
        if max_s < 1:
            continue
        for add in combinations(free, h-k):
            H = seed | sum(add)
            allowed = H | horizontal
            def visit(off, used, cand):
                s = len(off)
                if used == H:
                    hist[s, h] += 1
                if s == max_s:
                    return
                for i, q in enumerate(cand):
                    row = D[q]
                    rays = [row[t] for t in off]
                    if s >= k-1 and any(rays.count(v) + bool(base[q] & v) >= k
                                        for v in set(rays)):
                        continue
                    nxt = used | base[q]
                    for v in rays:
                        nxt |= v & low
                    visit(off + (q,), nxt,
                          [t for t in cand[i+1:] if row[t] & allowed])
            visit((e2,), seed, [q for q, need in pool if need & ~H == 0])
    return hist

for k, min_m in [(3, 6), (4, 8), (5, 9)]:
    for A in axes(k):
        hist = planar_profiles(A)
        # For an unenumerated h>8 use the conservative lower bound 9.
        def cost(s):
            v = min((h for h in range(k, 9) if hist[s, h]), default=9)
            return v if k+s+v <= 16 else 99
        @lru_cache(None)
        def other_cost(n, cap):
            if n == 0:
                return 0
            return min(cost(j) + other_cost(n-j, cap)
                       for j in range(1, min(n, cap)+1))
        initial = Counter()
        viable = Counter()
        for (s, h), count in sorted(hist.items()):
            m = k+s
            if m < min_m:
                continue
            r_min = (17-k+s-1)//s
            if h + (r_min-1)*k > 16:
                continue
            initial[m] += count
            # All other planes through the axis have at most s off-axis
            # points. Their nonaxial direction sets are pairwise disjoint.
            if h + other_cost(17-m, s) <= 16:
                viable[m, h] += count
        print("A", A, "cores_by_m", dict(initial),
              "after_plane_budget_(m,h)", dict(viable), flush=True)
```
