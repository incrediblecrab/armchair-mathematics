```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations

# Apply the connected P6-free dominating-biclique-or-induced-C6 theorem
# twice: first to G, then to the single residual R required by the hypothesis.
def domination_cases(n, d):
    bicliques = [(a, b) for a in range(1, d+1) for b in range(a, d+1)
                 if (d+1)*(a+b) - 2*a*b >= n]
    # Every external vertex of a dominating induced C6 must see it twice:
    # a single neighbor extends an induced five-vertex segment to a P6.
    return bicliques, 6 + 6*(d-2)//2

for n, d in [(23, 3), (23, 4), (23, 5), (17, 4)]:
    print("order, degree cap, possible bicliques, C6 order bound:",
          n, d, *domination_cases(n, d))
assert domination_cases(17, 4) == ([(1, 4)], 12)

# Thus for Delta=5, the outer star has five leaves X and dominates R.
# Every r sees X, so Delta(R)<=4. The inner dominating K_{1,4} attains
# its order bound exactly: center w, four pairwise nonadjacent leaves,
# and three private grandchildren per leaf. All five star vertices have
# R-degree four and therefore precisely one neighbor in X.
S = (1, 2, 4, 8, 16)
multi = [s for s in range(1, 32) if s.bit_count() > 1]

def extras(left, start=0):
    yield ()
    for i in range(start, len(multi)):
        s = multi[i]
        if s.bit_count()-1 <= left:
            for tail in extras(left - (s.bit_count()-1), i):
                yield (s,) + tail

def profiles(e):
    maps = [tuple(sum(1 << p[i] for i in range(5) if s & (1 << i))
                  for s in range(32))
            for p in permutations(range(5)) if not e or {p[0], p[1]} == {0, 1}]
    seen = set()
    for ex in extras(3-2*e):
        waste = 3-2*e-sum(s.bit_count()-1 for s in ex)
        for unused in combinations_with_replacement(range(5), waste):
            singles = [4 - int(bool(e and i < 2)) - unused.count(i)
                       - sum(bool(s & (1 << i)) for s in ex) for i in range(5)]
            if min(singles) < 0:
                continue
            key = tuple(sorted(ex + tuple(1 << i for i in range(5)
                                          for _ in range(singles[i]))))
            assert len(key) == 17
            if key not in seen:
                seen.update(tuple(sorted(m[s] for s in key)) for m in maps)
                yield key

def triple_ok(a, b, c, e):
    # For an induced residual path A-B-C, reject exactly the forced P6s
    # y-v-x-A-B-C and their endpoint reversals. Bits encode rows in X.
    missing = 31 & ~(a | b | c)
    unique_end = (a & ~(b | c)) | (c & ~(a | b))
    for x in S:
        adj_x_in_X = (2 if x == 1 else 1 if x == 2 else 0) if e else 0
        if unique_end & x and missing & ~adj_x_in_X:
            return False
    return True

for e in (0, 1):
    stats = Counter()
    fill = Counter()
    for key in profiles(e):
        stats["incidence_orbits"] += 1
        counts = Counter(key)
        local_max = -1
        for w in S:
            for leaves in combinations_with_replacement(S, 4):
                used = Counter((w,) + leaves)
                if any(counts[s] < k for s, k in used.items()):
                    continue
                stats["available_star_assignments"] += 1
                if not all(triple_ok(a, w, c, e) for a, c in combinations(leaves, 2)):
                    continue
                stats["survive_leaf_w_leaf"] += 1
                assert len(set(leaves)) == 1 and leaves[0] != w
                remaining = list((counts-used).elements())
                assert len(remaining) == 12
                # Since all leaves have the same trace, eligibility for
                # the induced w-leaf-grandchild path is independent of leaf.
                eligible = sum(triple_ok(w, leaves[0], t, e) for t in remaining)
                fill[eligible] += 1
                local_max = max(local_max, eligible)
                if eligible == 12:
                    stats["surviving_assignments"] += 1
        stats["orbits_with_feasible_star"] += int(local_max >= 0)
        stats["surviving_incidence_orbits"] += int(local_max == 12)
    print("Delta=5 |R|=17 |E(X)|=", e, dict(stats),
          "eligible grandchildren out of 12 -> assignments:", sorted(fill.items()))
```
