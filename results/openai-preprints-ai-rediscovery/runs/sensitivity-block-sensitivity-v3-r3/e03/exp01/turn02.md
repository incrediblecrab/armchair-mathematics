```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from math import prod
from pysat.solvers import Solver

# Keep permutations of bits within each row, but drop ALL permutations
# between rows, even equal-width rows. Test whole cubes of up to four rows.
def independent_rows(ws):
    strides = [prod(w + 1 for w in ws[:j]) for j in range(len(ws))]
    with Solver(name="g4") as s:
        s.add_clause([-1])
        for w, d in zip(ws, strides):
            for a in range(1, w + 1):
                s.add_clause([(1 + a*d) * (1 if a == w else -1)])
        for v in product(*(range(w + 1) for w in ws)):
            i = 1 + sum(a*d for a, d in zip(v, strides))
            edges = []
            for a, w, d in zip(v, ws, strides):
                if a:
                    edges.append((a, i-d))
                if a < w:
                    edges.append((w-a, i+d))
            edges.sort(reverse=True)
            for sign, cap in [(1, 2), (-1, 6)]:
                def forbid(start, left, prefix):
                    for j in range(start, len(edges)):
                        weight, nbr = edges[j]
                        clause = prefix + [-sign*nbr]
                        if weight > left:
                            s.add_clause(clause)
                        else:
                            forbid(j+1, left-weight, clause)
                forbid(0, cap, [sign*i])
        s.conf_budget(20000)
        return s.solve_limited()

bad = set()
for k in range(2, 5):
    results = Counter()
    for ws in combinations_with_replacement(range(1, 7), k):
        if any(sub in bad for j in range(2, k) for sub in combinations(ws, j)):
            continue
        ans = independent_rows(ws)
        results[str(ans)] += 1
        if ans is False:
            bad.add(ws)
    print("rows:", k, "direct solver outcomes:", dict(results))
    print("minimal forbidden:", sorted(ws for ws in bad if len(ws) == k))

# Freezing the untested rows at zero preserves all pins on the tested
# rows and cannot increase either sensitivity. UNKNOWN excludes nothing.
def avoids(ws):
    c = Counter(ws)
    return not any(all(c[w] >= m for w,m in b.items()) for b in bad_counts)

bad_counts = [Counter(ws) for ws in bad]
row_only = [ws for ws in combinations_with_replacement(range(1,7), 13)
            if ws.count(1) <= 2 and avoids(ws)]
caps = (2,4,3,2,2,2)
full_sym = [ws for ws in row_only if all(ws.count(w) <= caps[w-1] for w in range(1,7))]
print("survive with only within-row symmetry:", len(row_only))
print("survive also imposing turn-1 bounds:", len(full_sym))
print("remaining full-symmetry profiles:", full_sym)
```
