```python
from itertools import combinations_with_replacement
from collections import Counter
from math import factorial, prod

# X is H[A,C]. The seven planted neighbors leave each row/column
# vertex at most two incidences in H outside its planted neighborhood.
# For a G-edge (i,j), the surviving 3+9 profile from turn 1 needs
# column j to have two X-neighbors and a single d in D joined in H
# to row i AND both of those neighbors. Thus all three rows need
# degree <=1 in X. The other profile is the transpose, using b in B.
# These necessary tests allow different witnesses to reuse incidences
# freely: failure even in this relaxation rules out a joint realization.
masks = [m for m in range(32) if m.bit_count() <= 2]
totals = Counter()
best = {}
for rows in combinations_with_replacement(masks, 5):
    cols = tuple(sum(((r >> j) & 1) << i for i, r in enumerate(rows))
                 for j in range(5))
    if any(c.bit_count() > 2 for c in cols):
        continue
    weight = factorial(5) // prod(factorial(n) for n in Counter(rows).values())
    totals["degree-feasible labeled matrices"] += weight
    sr = sum(1 << i for i, r in enumerate(rows) if r.bit_count() == 2)
    sc = sum(1 << j for j, c in enumerate(cols) if c.bit_count() == 2)
    holes = endpoint_fail = triple_fail = 0
    for i, r in enumerate(rows):
        for j, c in enumerate(cols):
            if (r >> j) & 1:
                continue
            holes += 1
            by_col = c.bit_count() == 2 and r.bit_count() < 2
            by_row = r.bit_count() == 2 and c.bit_count() < 2
            endpoint_fail += not (by_col or by_row)
            triple_fail += not ((by_col and not (c & sr)) or
                                (by_row and not (r & sc)))
    for test, fail in (("endpoint", endpoint_fail), ("triple", triple_fail)):
        if not fail:
            totals[test + " joint survivors"] += weight
        if test not in best or fail < best[test][0]:
            best[test] = (fail, holes, rows, weight)
        elif fail == best[test][0]:
            f, h, ex, count = best[test]
            best[test] = (f, h, ex, count + weight)

print("degree-feasible labeled X:", totals["degree-feasible labeled matrices"])
for test in ("endpoint", "triple"):
    f, h, ex, count = best[test]
    print(test, "joint survivors:", totals[test + " joint survivors"],
          "minimum number of present G-edges without a possible witness:", f,
          "labeled matrices attaining minimum:", count,
          "example H row masks:", ex, "present G-edges in example:", h)
print("matrices requiring full-graph completion or matching DP:",
      totals["triple joint survivors"])
```
