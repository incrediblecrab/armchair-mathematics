```python
from itertools import combinations, product
from collections import Counter
from math import comb

# Rows and columns 0..9 are high, 10..19 low. The low matching is (i,i), 10<=i<15.
H = [(0,0),(1,0),(1,1),(2,1),(2,2),   # six-vertex path
     (3,3),(4,3),(5,3), (6,4),(6,5),(6,6),  # opposite stars
     (7,7),(8,7), (9,8),(9,9)]          # opposite three-vertex paths
hh = [sum(1 << j for i,j in H if i == r) for r in range(10)]
c = 3
leaves = tuple(r for r in range(10) if hh[r] & (1 << c))
assert leaves == (3,4,5) and len(H) == 15

# A critical leaf entry (r,c) needs a sole-entry rectangle A x B,
# |A|+|B|=16. Thus |N(A)| <= 21-|B| = |A|+5.
# Enumerate a relaxation of every possible small row shore, leaving BOTH
# mixed blocks free. Ignoring unnamed mixed neighbors only weakens the test.
def small_shores(r):
    domains = []
    for a in range(1,7):
        for extra in combinations([i for i in range(20) if i != r], a-1):
            if any(i in leaves for i in extra):
                continue  # another fixed entry in column c
            high_cols = hh[r]
            for i in extra:
                if i < 10:
                    high_cols |= hh[i]
            low_rows = [i for i in extra if i >= 10]
            nh = high_cols.bit_count()
            for i in low_rows:
                # None of this row's high neighbors can be c, already counted.
                nh = max(nh, 1 + 6 - int(i < 15))
            nl = 7 - hh[r].bit_count()  # distinct low neighbors of the leaf
            if nh + nl <= a + 5:
                domains.append((1 << r) | sum(1 << i for i in extra))
    return domains

D = {r: small_shores(r) for r in leaves}
for r, dom in D.items():
    core = (1 << 20) - 1
    for A in dom:
        core &= A
    print("leaf", r, "small shore counts for sizes 1..6",
          [sum(A.bit_count() == a for A in dom) for a in range(1,7)],
          "common rows", [i for i in range(20) if core >> i & 1])
    assert dom and not any(A >> 10 for A in dom)

# Expansion forces the three shores at c to be disjoint:
# if A_i,A_j intersect, c belongs to both neighborhoods but not to
# N(A_i intersect A_j). Expansion of intersection and union contradicts
# |N(A_t)|<=|A_t|+5. The union avoids the other five neighbors of c,
# so has size <=15, within the stipulated expansion range.
pair_counts = {}
for r,s in combinations(leaves,2):
    pair_counts[r,s] = sum(not (A & B) for A in D[r] for B in D[s])
print("disjoint small-shore pairs:", pair_counts)

# All three shores avoid the four low neighbors of c. Together they
# therefore have at most 16 rows. Conservatively allow every large size.
sizes = [{A.bit_count() for A in D[r]} | set(range(7,15)) for r in leaves]
triples = [t for t in product(*map(sorted,sizes)) if sum(t) <= 16]
print("capacity-feasible ordered size triples by number of small shores:",
      dict(sorted(Counter(sum(a <= 6 for a in t) for t in triples).items())))
assert triples and all(sum(a <= 6 for a in t) >= 2 for t in triples)
assert not any(pair_counts.values())
print("Simultaneous witnesses impossible already for the three entries at column 3.")
```
