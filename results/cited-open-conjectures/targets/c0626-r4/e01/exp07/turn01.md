```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache

q = 9
V = range(16)  # vertex i has bits (8,4,2,1); row=i//4, column=i%4
bits = [tuple((i >> b) & 1 for b in (3, 2, 1, 0)) for i in V]
plant = {0: 3, 7: 6, 11: 6, 13: 6, 14: 6}
sub = [tuple(i for i in range(4) if m >> i & 1) for m in range(1, 15)]

def actions(planted):
    for p in permutations(range(4)):
        perm = [sum(bits[i][p[j]] << (3-j) for j in range(4)) for i in V]
        for flip in ([0] if planted else V):
            yield tuple(i ^ flip for i in perm)

def extreme_matrices(planted):
    fixed = plant if planted else {}
    free = sorted(set(V) - fixed.keys())
    for full in combinations(free, 5 if planted else 8):
        for last in set(free).difference(full):
            M = [fixed.get(i, 0) for i in V]
            for i in full:
                M[i] = 8
            M[last] = 1 if planted else 4
            yield tuple(M)

def solve(M):
    T = 36
    rowcap = tuple(sum(M[4*i:4*i+4]) for i in range(4))
    colcap = tuple(sum(M[j::4]) for j in range(4))
    MI = [tuple(sum(M[4*i+j] for i in I) for j in range(4)) for I in sub]

    @lru_cache(None)
    def margins(a, b, caps):
        a, b = 9*a, 9*b
        lo = max(0, a+b-T, a-caps[2], b-caps[1])
        hi = min(a, b, caps[3], caps[0]+a+b-T)
        return [(T-a-b+z, b-z, a-z, z) for z in range(lo, hi+1)]

    @lru_cache(None)
    def rows(a, b):
        return [(R, tuple(sum(R[i] for i in I) for I in sub))
                for R in margins(a, b, rowcap)]

    @lru_cache(None)
    def cols(c, d):
        # Minimize C(J)+M(I,J^c) over J, separately for each I.
        return [(C, tuple(sum(min(x,y) for x,y in zip(C,m)) for m in MI))
                for C in margins(c, d, colcap)]

    def check(h):
        rr = rows(*h[:2])
        if rr:
            for C, bound in cols(*h[2:]):
                for R, demand in rr:
                    if all(a <= b for a,b in zip(demand,bound)):
                        return R,C

    # These h have an especially useful extension certificate: for q'>9,
    # add q'-9 selected copies at each of the four indicated full cells.
    slopes = {}
    for F in combinations((i for i in V if M[i] == 8), 4):
        h = tuple(map(sum, zip(*(bits[i] for i in F))))
        slopes[h] = F
    central = lambda h: (sum((x-2)**2 for x in h), h)
    for h in sorted(slopes, key=central):
        rc = check(h)
        if rc:
            return 'extendible', (h, *rc, slopes[h])
    for h in sorted(product(range(5), repeat=4), key=central):
        if h not in slopes:
            rc = check(h)
            if rc:
                return 'base_only', (h, *rc)
    return 'no_target', None

for planted in (True, False):
    group = list(actions(planted))
    seen = set()
    orbits, matrices = Counter(), Counter()
    examples = {}
    for M in extreme_matrices(planted):
        if M in seen:
            continue
        assert sum(M) == 68 and max(M) == 8
        orbit = {tuple(M[i] for i in g) for g in group}
        seen.update(orbit)
        status, cert = solve(M)
        orbits[status] += 1
        matrices[status] += len(orbit)
        examples.setdefault(status, (M, cert))
    print("planted" if planted else "whole cube", "extreme capacities:",
          "orbit counts", dict(orbits), "labeled counts", dict(matrices),
          "examples (capacity, (h,R,C[,four full cells]))", examples, flush=True)
```

