```python
from itertools import combinations
from collections import Counter
from functools import reduce
from operator import and_

def budgets(p, k):
    def visit(prefix, lo, left):
        if len(prefix) >= 2:
            yield prefix
        for d in range(lo, left + 1):
            yield from visit(prefix + (d,), d, left - d)
    yield from visit((), k, p - 1)

def cross(p, D):
    return [p - 1 - d - max(D[:i] + D[i+1:]) for i, d in enumerate(D)]

def mask(S):
    return sum(1 << x for x in S)

def slope_reps(p, d, inv):
    # Every orbit meets the sets containing 0,1. Mark every such orbit member.
    seen = set()
    for tail in combinations(range(2, p), d - 2):
        B = (0, 1) + tail
        if mask(B) in seen:
            continue
        for a in B:
            for b in B:
                if a != b:
                    t = inv[(b-a) % p]
                    seen.add(mask((t*(x-a)) % p for x in B))
        yield B

def capacity_column(p, d, ks):
    inv = [0] + [pow(x, -1, p) for x in range(1, p)]
    best = {k: 1 for k in ks}
    for B in slope_reps(p, d, inv):
        bm = mask(B)
        # S=-A is a subset of B since (0,1) is marked. An affine change
        # of B is induced by (x,y) -> (a*x+b*(y-1),y), fixing the marker.
        pts = [(0, 1)]
        elig = {s: 0 for s in B}
        for y in range(1, p):
            for x in range(p):
                if (x, y) == (0, 1):
                    continue
                if y != 1 and not (bm >> ((x*inv[(y-1) % p]) % p) & 1):
                    continue
                good = [s for s in B if bm >> (((x+s)*inv[y]) % p) & 1]
                if len(good) < min(ks):
                    continue
                i = len(pts)
                pts.append((x, y))
                for s in good:
                    elig[s] |= 1 << i
        N = len(pts)
        adj = [0]*N
        slope = [[-1]*N for _ in pts]
        axbit = [[1 << ((y*h-x) % p) for h in range(p)] + [0]
                 for x,y in pts]
        for i, (x,y) in enumerate(pts):
            for j in range(i):
                u,v = pts[j]
                h = p if y == v else ((x-u)*inv[(y-v) % p]) % p
                slope[i][j] = slope[j][i] = h
                if h == p or bm >> h & 1:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        for k in ks:
            for S in combinations(B, k):
                sm = mask(S)
                cand = reduce(and_, (elig[s] for s in S))
                if 1 + cand.bit_count() <= best[k]:
                    continue
                chosen = [0]
                def extend(cand):
                    m = len(chosen)
                    if m > best[k]:
                        best[k] = m
                    while m + cand.bit_count() > best[k]:
                        bit = cand & -cand
                        cand ^= bit
                        i = bit.bit_length()-1
                        if m+1 >= k:
                            counts = {}
                            for j in chosen:
                                h = slope[i][j]
                                v = counts.get(h, int(bool(sm & axbit[i][h]))) + 1
                                if v >= k:
                                    break
                                counts[h] = v
                            else:
                                chosen.append(i)
                                extend(cand & adj[i])
                                chosen.pop()
                            continue
                        chosen.append(i)
                        extend(cand & adj[i])
                        chosen.pop()
                extend(cand)
    return best

expected = {2:(1,2,2,4,4,6), 3:(2,2,4,4,6), 4:(1,2,3,5),
            5:(2,2,4), 6:(1,2), 7:(2,)}
C = {}
for d in range(2, 8):
    col = capacity_column(23, d, range(2, d+1))
    print("p23 column", d, col, flush=True)
    for k,c in col.items():
        C[k,d] = c
        assert c == expected[k][d-k], (k,d,c)

totals = Counter()
maxima = []
for k in range(2, 12):
    mx = 0
    for D in budgets(23, k):
        ns = cross(23, D)
        totals['all'] += 1
        totals['cross'] += sum(ns) >= 23-k
        bound = sum(min(n, C.get((k,d), n)) for n,d in zip(ns,D))
        mx = max(mx, bound)
        totals['capacity'] += bound >= 23-k
    maxima.append(mx)
print("p23 counts", dict(totals), "maxima", maxima, flush=True)
assert maxima == [20,19,17,15,13,12,12,8,4,0]
assert (totals['all'], totals['cross'], totals['capacity']) == (1684,1206,0)

from math import gcd
for k in range(3,8):
    stages = Counter()
    by_r = Counter()
    values = Counter()
    for D in budgets(29, k):
        stages['all'] += 1
        ns = cross(29, D)
        if sum(ns) < 29-k:
            continue
        stages['cross'] += 1
        E = 28-sum(D)
        heights = E + len(D)-2
        ns = [min(n, heights*min(k,d-k+1),
                  gcd(k-1,28) if d == k else n) for d,n in zip(D,ns)]
        if min(ns) < 1 or sum(ns) < 29-k:
            continue
        stages['fiber+diagonal'] += 1
        by_r[len(D)] += 1
        values.update(set(D))
    print("p29", k, dict(stages), "by r", dict(sorted(by_r.items())),
          "budget incidences by d", dict(sorted(values.items())), flush=True)
```
