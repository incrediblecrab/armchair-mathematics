```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb
from random import Random
import numpy as np

N = 14
xy = [divmod(z, N) for z in range(N*N)]
fiber = [2*(x % 2) + y % 2 for x, y in xy]
coset = [[(y-d*x) % 7 if d < 7 else x % 7 for x, y in xy]
         for d in range(8)]
singletons = [tuple(int(i == a) + int(i == b) for i in range(4))
              for a, b in combinations_with_replacement(range(4), 2)]

@lru_cache(None)
def plans(m):
    # p_i pairs and s_i singles contribute p_i+s_i copies of parity i.
    # Since 14 is even, their XOR vanishes iff all four counts agree mod 2.
    out = []
    for p in product(*(range(min(12, v//2) + 1) for v in m)):
        if sum(p) != 12:
            continue
        for s in singletons:
            if (all(2*p[i]+s[i] <= m[i] for i in range(4)) and
                len({(p[i]+s[i]) % 2 for i in range(4)}) == 1):
                out.append(p)
                break
    return tuple(out)

@lru_cache(None)
def local(c):
    # best[a]: minimum possible size of the largest remaining coset
    # after choosing exactly a disjoint same-coset pairs.
    best = {0: 0}
    for v in c:
        nxt = {}
        for a, h in best.items():
            for j in range(min(v//2, 6-a)+1):
                k = a+j
                nxt[k] = min(nxt.get(k, 8), max(h, v-2*j))
        best = nxt
    m = sum(c)
    masks = [0]*(min(12, m//2)+1)
    for a, h in best.items():
        r = m-2*a
        # Exact matching number of the remaining complete multipartite graph.
        for b in range(min(6, r//2, r-h)+1):
            masks[a+b] |= 1 << a
    return tuple(masks)

@lru_cache(None)
def add_masks(u, v):
    out = 0
    while u:
        t = u & -u
        out |= v << (t.bit_length()-1)
        u -= t
    return out & 127

@lru_cache(maxsize=20000)
def direction_passes(hist):
    tabs = tuple(map(local, hist))
    for p in plans(tuple(map(sum, hist))):
        left = add_masks(tabs[0][p[0]], tabs[1][p[1]])
        right = add_masks(tabs[2][p[2]], tabs[3][p[3]])
        if add_masks(left, right) & 64:
            return True
    return False

def direction_mask(A):
    mask = 0
    for d, row in enumerate(coset):
        h = [[0]*7 for _ in range(4)]
        for z in A:
            h[fiber[z]][row[z]] += 1
        hist = tuple(tuple(sorted(v)) for v in h)
        mask |= int(direction_passes(hist)) << d
    return mask

back = np.array([[14*((u-x) % 14)+(v-y) % 14 for u, v in xy]
                 for x, y in xy], dtype=np.intp)

def exact(A):
    D = np.zeros((15, 196), dtype=np.int64)
    D[0, 0] = 1
    prefixes = [D.astype(bool)]
    for i, z in enumerate(A, 1):
        for j in range(min(14, i), 0, -1):
            D[j] += D[j-1, back[z]]
        prefixes.append(D.astype(bool))
    assert int(D[14].sum()) == comb(len(A), 14)
    nzero = int(D[14, 0])
    if not nzero:
        return 0, ()
    j = 14
    target = 0
    witness = []
    for i in range(len(A)-1, -1, -1):
        if not prefixes[i][j, target]:
            z = A[i]
            witness.append(z)
            target = back[z, target]
            j -= 1
            assert prefixes[i][j, target]
    assert j == target == 0 and len(set(witness)) == 14
    assert all(sum(xy[z][k] for z in witness) % 14 == 0 for k in (0, 1))
    return nzero, tuple(sorted(witness))

def experiment(name, candidates):
    cuts = []
    reps, labeled = Counter(), Counter()
    by_dirs, weighted_dirs = Counter(), Counter()
    best = None
    for tag, A, weight in candidates:
        A = tuple(sorted(A))
        assert len(A) == len(set(A)) == 29
        k = direction_mask(A).bit_count()
        by_dirs[k] += 1
        weighted_dirs[k] += weight
        if k:
            verdict = "pair_certificate"
        else:
            amask = sum(1 << z for z in A)
            if any(amask & cut == cut for cut in cuts):
                verdict = "previous_zero_subset"
            else:
                nzero, W = exact(A)
                if nzero == 0:
                    print("COUNTEREXAMPLE", name, tag, [xy[z] for z in A],
                          "D14(0)=0", flush=True)
                    raise SystemExit
                cuts.append(sum(1 << z for z in W))
                if best is None or nzero < best[0]:
                    best = (nzero, tag, [xy[z] for z in W])
                verdict = "DP_positive"
        reps[verdict] += 1
        labeled[verdict] += weight
    print(name, "verdicts (representatives, weighted):", dict(reps), dict(labeled))
    print("successful directions -> (representatives, weighted):",
          {k: (by_dirs[k], weighted_dirs[k]) for k in sorted(by_dirs)})
    print("smallest D14(0) among fresh DPs, tag, zero subset:", best, flush=True)

profiles = [p for p in combinations_with_replacement(range(30), 4) if sum(p) == 29]
bad_profiles = [p for p in profiles if not plans(p)]
print("sorted parity profiles:", len(profiles), "infeasible before geometry:",
      len(bad_profiles), bad_profiles[:12], flush=True)

def uniform():
    rng = Random(140629)
    for i in range(1024):
        yield i, rng.sample(range(196), 29), 1

experiment("uniform seed=140629", uniform())

# Exhaustive structured search: a full F7-line in each parity fiber, plus
# one off-line point. Normalize the extra point to fiber 0, F7-coordinate
# (0,1), and its fiber's line to y=0. Other fibers' lines are unrestricted.
lines = [frozenset((x, (d*x+c) % 7) for x in range(7)) if d < 7
         else frozenset((c, y) for y in range(7))
         for d in range(8) for c in range(7)]
line_id = {L: i for i, L in enumerate(lines)}
perms = []
for a, b in product(range(1, 7), range(7)):
    perms.append(tuple(line_id[frozenset(((a*x+b*(y-1)) % 7, y)
                                         for x, y in L)] for L in lines))

def lift(p, r):
    return r + 7*((p-r) % 2)

def point(i, x, y):
    return 14*lift(i//2, x) + lift(i % 2, y)

def line_family():
    seen = set()
    total = 0
    for t in combinations_with_replacement(range(56), 3):
        if t in seen:
            continue
        # Sorting only permutes the three nonzero parity labels. The affine
        # map on the F7 coordinates is always common to all four fibers.
        orbit = {tuple(sorted(g[z] for z in t)) for g in perms}
        seen.update(orbit)
        weight = len(orbit) * (1 if len(set(t)) == 1 else
                               3 if len(set(t)) == 2 else 6)
        total += weight
        A = [point(i, x, y) for i, z in enumerate((0,)+t) for x, y in lines[z]]
        A.append(point(0, 0, 1))
        yield t, A, weight
    assert total == 56**3 and len(seen) == comb(58, 3)

experiment("four full fiber-lines + one off-line point", line_family())
```
