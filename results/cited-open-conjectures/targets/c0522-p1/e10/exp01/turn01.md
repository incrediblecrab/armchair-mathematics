```python
from collections import Counter
from itertools import combinations
from math import comb

# First test the proposed joint maximum-mask argument when H[B] is empty.
# q = number of columns outside the component of a and outside the barrier.
# If the barrier is empty, the t-side consists of t and q columns, q even.
# If nonempty, the B clique permits just one other odd component, containing
# q columns; t is a singleton. In both cases q>0 and no column is on a's side.
shapes = {j: [] for j in range(10)}
for j in shapes:
    for q in range(2, 10, 2):
        companions = 10 - q
        if j + companions <= 9:
            shapes[j].append(("cut", q, companions))
    for q in range(1, 10, 2):
        companions = 9 - q
        if q <= j and j + companions <= 9:
            shapes[j].append(("barrier", q, companions))

# Descend in j. A higher-rank barrier target has spent ALL its noncolumn
# degree on companions containing its own mask, so cannot help a lower rank.
# At most one companion of a cut target can be x.
unavailable_to_lower = set()
surviving_shapes = {}
for j in reversed(range(10)):
    keep = []
    for kind, q, d in shapes[j]:
        if kind == "cut" and d > 1 and all(
            rank in unavailable_to_lower for rank in range(q, 10)
        ):
            continue
        keep.append((kind, q, d))
    surviving_shapes[j] = keep
    if all(kind == "barrier" and q == j and d + j == 9 for kind, q, d in keep):
        unavailable_to_lower.add(j)

assert all(kind == "barrier" for keep in surviving_shapes.values()
           for kind, _, _ in keep)
class_sizes = {}
for j, keep in sorted(surviving_shapes.items()):
    if not keep:
        continue
    # Equal-rank companions must have the identical mask. Only one
    # outsider in the whole graph can use x as a noncolumn H-neighbor.
    cap = 7 if j == 1 else 6
    class_sizes[j] = [
        m for m in range(1, cap + 1)
        if m * max(0, (9 - j) - (m - 1)) <= 1
    ]
ranks = [j for j, sizes in class_sizes.items() if sizes]
print("e=0: possible sizes of one identical-mask class (necessary):", class_sizes)
print("e=0: minimum total outsider contacts:", 12 * min(ranks), "capacity:", 55)

# For EVERY e, include the required witness for ax in the joint test.
# Unlike an outsider, x has a known mask and at most one noncolumn H-neighbor.
# The root witness itself fixes a G-perfect matching on B+{x}:
# xy and four pairs on B-y. Keep just these guaranteed edges, the guaranteed
# adjacencies of a,a',x, and one proposed matching containing ax. If ax is not
# forced even in this subgraph, adding the unknown edges cannot make it forced.
#
# Labels: a=0, a'=1, x=2, y=3, B-y=4..11 (consecutive matched pairs),
# outsiders=12..23. Allow x to miss outsider 12 even if it misses none.
a, twin, x, y = 0, 1, 2, 3
B = set(range(3, 12))
T = set(range(12, 24))
root_pairs = {(4, 5), (6, 7), (8, 9), (10, 11)}

def guaranteed(u, v):
    u, v = sorted((u, v))
    if u in (a, twin):
        return v not in B
    if u == x:
        return v == y or v in T - {12}
    return (u, v) in root_pairs

def pairings(vertices):
    if not vertices:
        yield ()
        return
    u, *rest = vertices
    for i, v in enumerate(rest):
        for more in pairings(rest[:i] + rest[i+1:]):
            yield ((u, v),) + more

# Local positions 0,1 are always a,x. The other ten have 945 pairings.
pair_list = list(pairings(list(range(2, 12))))
assert len(pair_list) == 945

def matching_counts(adj):
    memo = {0: 1}
    def p(mask):
        if mask not in memo:
            bit = mask & -mask
            rest = mask ^ bit
            partners = rest & adj[bit.bit_length() - 1]
            count = 0
            while partners:
                v = partners & -partners
                partners ^= v
                count += p(rest ^ v)
            memo[mask] = count
        return memo[mask]
    return p(4095), p(4092)

half_orbits = labelled_halves = tests = labelled_tests = failures = 0
mins = {}
difference_hist = Counter()
for full in range(5):
    for single in range(5 - full):
        cols = list(range(4, 4 + 2 * full))
        cols += [4 + 2 * i for i in range(full, full + single)]
        col_weight = comb(4, full) * comb(4 - full, single) * 2**single
        for has_y in (0, 1):
            for has_twin in (0, 1):
                nt = 10 - len(cols) - has_y - has_twin
                for has_exception in (0, 1):
                    ordinary = nt - has_exception
                    if not 0 <= ordinary <= 11:
                        continue
                    L = ([a, x] + [twin] * has_twin + [y] * has_y + cols
                         + [12] * has_exception + list(range(13, 13 + ordinary)))
                    assert len(L) == len(set(L)) == 12
                    weight = col_weight * comb(11, ordinary)
                    half_orbits += 1
                    labelled_halves += weight
                    base = [0] * 12
                    for i, j in combinations(range(12), 2):
                        if guaranteed(L[i], L[j]):
                            base[i] |= 1 << j
                            base[j] |= 1 << i
                    for M in pair_list:
                        if has_twin and any(
                            (L[i] == twin and L[j] in B) or
                            (L[j] == twin and L[i] in B) for i, j in M
                        ):
                            continue
                        adj = base.copy()
                        for i, j in M:
                            adj[i] |= 1 << j
                            adj[j] |= 1 << i
                        total, using_ax = matching_counts(adj)
                        assert using_ax > 0
                        avoiding = total - using_ax
                        tests += 1
                        labelled_tests += weight
                        failures += avoiding == 0
                        difference_hist[avoiding] += 1
                        key = (has_twin, nt)
                        mins[key] = min(mins.get(key, avoiding), avoiding)

assert labelled_halves == comb(22, 10)
print("all e: half orbits, labelled halves:", half_orbits, labelled_halves)
print("all e: (half, proposed matching) tests, labelled:", tests, labelled_tests)
print("cases in which ax was forced:", failures)
print("minimum p(S)-p(S-{a,x}) by (twin present, outsider count):", sorted(mins.items()))
print("global minimum and number of representative tests attaining it:",
      min(difference_hist), difference_hist[min(difference_hist)])
```
