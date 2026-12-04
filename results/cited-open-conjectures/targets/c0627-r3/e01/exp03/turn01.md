```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
import random
import numpy as np

q = 9

@lru_cache(None)
def edges(n):
    return tuple(combinations(range(n), 2))

@lru_cache(None)
def height_vectors(n):
    return np.array(list(product(range(n - 1), repeat=n)), dtype=np.int16)

def profile(n, m, b, targets=None):
    # Vertex 0 is the bridge endpoint. Apply Tutte's integral f-factor
    # criterion to the multigraph with exactly m[e] parallel copies.
    M = 1 << n
    adj = np.zeros((n, n), dtype=np.int16)
    for (i, j), c in zip(edges(n), m):
        adj[i, j] = adj[j, i] = c
    h = height_vectors(n)
    f = q * h
    f[:, 0] -= b
    H = h.sum(axis=1)
    keep = ((f >= 0) & (f <= adj.sum(axis=1))).all(axis=1)
    keep &= (q * H - b) % 2 == 0
    if targets is not None:
        keep &= np.isin(H, targets)
    f, H = f[keep], H[keep]
    bits = np.array([[(s >> i) & 1 for i in range(n)] for s in range(M)],
                    dtype=np.int16)
    cross = bits @ adj @ bits.T
    fs = bits @ f.T
    comps = []
    for s in range(M):
        remaining, cs = s, []
        while remaining:
            c = remaining & -remaining
            while True:
                cc = c
                for i in range(n):
                    if remaining & (1 << i) and cross[c, 1 << i]:
                        cc |= 1 << i
                if cc == c:
                    break
                c = cc
            cs.append(c)
            remaining ^= c
        comps.append(cs)
    good = np.ones(len(H), dtype=bool)
    full = M - 1
    for A in range(M):
        free = full ^ A
        B = free
        while True:
            # Degree sum over B in G-A, including both ends internal to B.
            lhs = fs[A] - fs[B] + cross[B, free]
            odd = 0
            for C in comps[free ^ B]:
                odd = odd + ((fs[C] + cross[C, B]) & 1)
            good &= lhs >= odd
            if B == 0:
                break
            B = (B - 1) & free
    return tuple(map(int, np.unique(H[good])))

def allocations(d, n, cap):
    if n == 1:
        if 0 <= d <= cap:
            yield (d,)
        return
    for a in range(max(0, d - (n - 1) * cap), min(d, cap) + 1):
        for t in allocations(d - a, n - 1, cap):
            yield (a,) + t

e5 = edges(5)
matchings = []
for i, j, k, l in combinations(range(5), 4):
    matchings.append(tuple((e5.index(a), e5.index(b)) for a, b in
                           [((i,j),(k,l)), ((i,k),(j,l)), ((i,l),(j,k))]))
scores = Counter()
rejected = []
worst = None
for d in allocations(12, 10, 8):
    m = tuple(8 - x for x in d)
    score = max(sum(min(m[a], m[b]) for a, b in pairs) for pairs in matchings)
    scores[score] += 1
    if worst is None or score < worst[0]:
        worst = (score, m)
    if score < 18:
        rejected.append(m)
print("K5 labelled count, histogram of best K4 score, minimum example:",
      sum(scores.values()), sorted(scores.items()), worst, flush=True)
if rejected:
    neg = [m for m in rejected if not profile(5, m, 0, (8,))]
    print("K5 exact residual tests, negatives, first negative:",
          len(rejected), len(neg), neg[:1], flush=True)

# Exhaust all vertices of the real K6 side-capacity polytope:
# the deficit multiset there must be 8,8,8,3,0,...,0.
e6 = edges(6)
edge_perms = []
for p in permutations(range(1, 6)):
    p = (0,) + p
    edge_perms.append(tuple(e6.index(tuple(sorted((p[i], p[j])))) for i,j in e6))
seen = set()
classes = Counter()
labelled = Counter()
examples = {}
for zero in combinations(range(15), 3):
    for mid in range(15):
        if mid in zero:
            continue
        m = tuple(0 if i in zero else 5 if i == mid else 8 for i in range(15))
        if m in seen:
            continue
        orb = {tuple(m[i] for i in perm) for perm in edge_perms}
        seen.update(orb)
        key = (profile(6, m, 0), profile(6, m, 1))
        classes[key] += 1
        labelled[key] += len(orb)
        examples.setdefault(key, m)
print("K6 corner sides: labelled, rooted isomorphism classes:",
      len(seen), sum(classes.values()), flush=True)
for key in sorted(classes):
    print("corner profiles b=0,1:", key, "rooted/labelled:", classes[key],
          labelled[key], "example:", examples[key])

rng = random.Random(9011)
interior = Counter()
for _ in range(64):
    while True:
        cuts = [-1] + sorted(rng.sample(range(41), 14)) + [41]
        d = tuple(v-u-1 for u,v in zip(cuts, cuts[1:]))
        if max(d) <= 8:
            break
    m = tuple(8-x for x in d)
    assert sum(m) == 93
    key = (profile(6, m, 0), profile(6, m, 1))
    interior[key] += 1
    examples.setdefault(key, m)
print("K6 uniform random labelled-side profile frequencies:", sorted(interior.items()))
bad = []
for a, c in combinations(list(examples) + [], 2):
    if not any(22-x in c[b] for b in (0,1) for x in a[b]):
        bad.append((examples[a], examples[c], a, c))
for a in examples:
    if not any(22-x in a[b] for b in (0,1) for x in a[b]):
        bad.append((examples[a], examples[a], a, a))
print("incompatible observed profile pairs (including self-pairs):", bad)
```
