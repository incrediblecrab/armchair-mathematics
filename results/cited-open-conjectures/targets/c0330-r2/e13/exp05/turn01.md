```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
import shutil
import numpy as np

# Ordinary tokens: verify the two local obstructions in the common
# neighborhood of four centers. On four remaining points the components
# are complete bipartite graphs between opposite edge types.
def biclique_path(a, b, extra):
    # extra permits at most one A-A step, realized by the added edge.
    # Any word satisfying these counts can be realized by distinct copies.
    @lru_cache(None)
    def extend(i, j, last, used):
        best = i + j
        if best == 7:
            return best
        if i < a and (last != 0 or (extra and not used)):
            best = max(best, extend(i + 1, j, 0, used or last == 0))
        if j < b and last != 1:
            best = max(best, extend(i, j + 1, 1, used))
        return best
    return extend(0, 0, -1, False)

twin_cases = twin_repairs = 0
for a in range(2, 15):
    for b in range(15 - a):
        if biclique_path(a, b, False) < 7:
            twin_cases += 1
            twin_repairs += biclique_path(a, b, True) == 7
assert twin_repairs == 0
# Two intersecting singleton types are in different opposite-pair
# components. A path ending at a singleton uses at most one other token.
singleton_max = max(1 + int(b > 0) + 1 + int(d > 0)
                    for b in range(13) for d in range(13 - b))
print("ordinary: P7-free twin multiplicity cases, successful repairs,",
      "maximum path through a repaired pair of intersecting singleton types:",
      twin_cases, twin_repairs, singleton_max)

# A low token has host degree <=8, so cannot center even after repair
# (center degree >=10). By the preceding tests all low tokens are single
# copies and form a base matching in any saturated ordinary candidate.
# At least ten points are active: an intersecting pair and its four
# pairwise-disjoint common neighbors. For L matching low tokens, the sum
# of their endpoint incidences is <=36-max(0,p-2L), and each consumes
# >=11 incidences. Each has complement degree <=13 by the common K4 test.
for p in range(10, 13):
    bounds = {}
    for L in range(p // 2 + 1):
        incidences = 36 - (p - 2*L)
        if 11*L <= incidences:
            bounds[L] = (8*(18-L) + min(13*L, incidences-2*L)) // 2
    print("ordinary active points", p, "intersection upper bounds by L:", bounds)
    assert max(bounds.values()) < 79

# Fourteen-point pass. Enumerate unlabeled connected simple unicyclic
# bases as dihedral necklaces of unlabeled rooted trees. A rooted tree
# is encoded by the sorted multiset of its children's IDs.
weights, children = [], []
def multisets(total, start=0):
    if not total:
        yield ()
        return
    for i in range(start, len(weights)):
        if weights[i] > total:
            break
        for tail in multisets(total-weights[i], i):
            yield (i,) + tail

for size in range(1, 13):
    new = list(multisets(size-1))
    weights.extend([size] * len(new))
    children.extend(new)

def necklaces():
    for length in range(3, 15):
        for bag in multisets(14):
            if len(bag) != length:
                continue
            counts = Counter(bag)
            start = bag[0]
            counts[start] -= 1
            def rec(prefix):
                if len(prefix) == length:
                    rev = prefix[::-1]
                    if all(prefix <= seq[i:]+seq[:i] for seq in (prefix, rev)
                           for i, t in enumerate(seq) if t == start):
                        yield prefix
                    return
                for t in counts:
                    if counts[t]:
                        counts[t] -= 1
                        yield from rec(prefix+(t,))
                        counts[t] += 1
            yield from rec((start,))

def edges_of(cycle):
    edges = [(i, (i+1) % len(cycle)) for i in range(len(cycle))]
    def attach(v, t):
        for child in children[t]:
            w = len(edges)
            edges.append((v, w))
            attach(w, child)
    for i, t in enumerate(cycle):
        attach(i, t)
    return edges

counts = Counter()
survivors = []
by_degree = Counter()
for cycle in necklaces():
    E = edges_of(cycle)
    counts["bases"] += 1
    N = [0]*14
    for u,v in E:
        N[u] |= 1 << v
        N[v] |= 1 << u
    d = [x.bit_count() for x in N]
    D = max(d)
    # A repaired target meets a point-star in at most four tokens:
    # if it has no center there this follows from a seven-letter path
    # with at most one star-star step; with a center there at most two
    # star tokens can occur. Thus at least seven tokens lie outside.
    if D > 11:
        continue
    counts["point_cap"] += 1
    # Original intersections + base/duplicate + duplicate/duplicate
    # + gains at the two new third points (including their mutual pair).
    upper = (sum(x*(x-1)//2 for x in d)
             + sum(sorted((d[u]+d[v]-1 for u,v in E), reverse=True)[:4])
             + 6 + 2*min(11,D+4) + 1)
    if upper < 79:
        continue
    counts["intersection_bound"] += 1
    full = (1 << 14)-1
    @lru_cache(None)
    def matching(mask):
        if not mask:
            return 0
        bit = mask & -mask
        rest = mask ^ bit
        opts = N[bit.bit_length()-1] & rest
        best = matching(rest)
        while opts and best < mask.bit_count()//2:
            b = opts & -opts
            opts ^= b
            best = max(best, 1 + matching(rest ^ b))
        return best
    masks = [(1<<u)|(1<<v) for u,v in E]
    good = all(matching(full ^ (a|b)) >= 4
               for a,b in combinations(masks,2) if a & b)
    matching.cache_clear()
    if good:
        counts["base_pair_packing"] += 1
        survivors.append(masks)
        by_degree[D] += 1

print("unicyclic necessary-filter counts:", dict(counts))
print("surviving bases by maximum simple degree:", sorted(by_degree.items()))
work = Path(mkdtemp(prefix="token_search_"))
np.save(work/"bases.npy", np.asarray(survivors, dtype=np.uint16).reshape(-1,14))
print("base masks for enlargement pass:", work/"bases.npy")
print("available native compiler:", shutil.which("c++") or shutil.which("g++"))
```
