```python
from itertools import permutations, combinations
from collections import Counter, defaultdict

# Project each report onto the marked items (those in at least one cycle swap).
# At a strictly allocation-changing swap of u,v, let U be the union of
# the mover's prefix above both and the opponent's prefix above both.
# At the first differing pick, both u,v remain. The next picker must rank
# u or v first among the then-remaining items (including u,v); otherwise
# she takes the same outsider and the mover gets both, with no bundle change.
# Thus exactly U has been removed. The critical turn is |U|+1.
#
# For two uses of the same swap, an unmarked item belongs to U at one use
# iff it does at the other: nobody ever swaps it past a marked item.
# So parity disagreement in the projected |U| rules out two active uses.
# If the projected residual sets and both projected residual orders agree,
# their full counterparts agree too (all comparisons involving an unmarked
# item are constant). From that turn RR therefore has identical bundle
# differences for the same orientation of the swap, regardless of prefix.

def sw(r, h):
    return r[:h] + (r[h+1], r[h]) + r[h+2:]

def signature(r, s, h):
    u, v = r[h:h+2]
    z = min(s.index(u), s.index(v))
    U = set(r[:h]) | set(s[:z])
    oriented = sw(r, h) if u > v else r
    return (len(U) % 2, tuple(g for g in oriented if g not in U),
            tuple(g for g in s if g not in U))

counts = defaultdict(Counter)
examples = defaultdict(list)

for size in range(3, 7):
    M = tuple(range(size))
    for j, k in combinations(range(size-1), 2):
        touched = set(M[j:j+2]) | set(M[k:k+2])
        P, Q = sw(M, j), sw(M, k)
        for A in permutations(M):
            for h in range(size-1):
                ap = set(A[h:h+2])
                if len(touched | ap) != size:
                    continue
                A1 = sw(A, h)
                for case in ("same", "commuting"):
                    if case == "commuting" and k == j+1:
                        continue
                    N = M if case == "same" else sw(P, k)
                    # Remove the common RR pick prefix across all six states.
                    # It contains no marked item, or the corresponding edge
                    # cannot change allocation. Some report varies at rank 1
                    # on the very next turn. Test both possible next pickers.
                    for first in ("A", "B"):
                        if first == "A":
                            if h != 0 or ap & touched or M[0] not in ap:
                                continue
                        else:
                            top = set(M[j:j+2])
                            if j != 0 or ap & top or A[0] not in top:
                                continue
                        key = (case, first)
                        c = counts[key]
                        c["normalized_layouts"] += 1
                        pairs = [
                            (signature(A, P, h), signature(A, Q, h)),
                            (signature(M, A, j),
                             signature(M if case == "same" else Q, A1, j)),
                            (signature(M, A, k),
                             signature(M if case == "same" else P, A1, k)),
                        ]
                        if any(p[0] != q[0] for p, q in pairs):
                            c["turn_parity_conflict"] += 1
                            continue
                        same = [i for i, (p, q) in enumerate(pairs) if p == q]
                        if same:
                            c[("opposite_A", "opposite_B_j", "opposite_B_k")[same[0]]] += 1
                            continue
                        c["unresolved"] += 1
                        if len(examples[key]) < 8:
                            examples[key].append((size, A, h, M, j, k, pairs))

for key in sorted(counts):
    c = counts[key]
    assert sum(c.values()) == 2*c["normalized_layouts"]
    print(key, dict(c))
    for example in examples[key]:
        print("unresolved marked layout (zero-based)", example)
```
