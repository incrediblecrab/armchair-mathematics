```python
from collections import Counter
from itertools import combinations
from math import comb, prod

# Close the twisted q=4 case directly from indexed subsequences.
# By row/column permutations put the unique deficient cell at (0,0).
m = [2] + [3]*11
E = [0]*4 + [1]*8
tables, indexed = Counter(), Counter()
for chosen in combinations(range(12), 6):
    x = E.copy()
    for j in chosen:
        x[j] += 2
    assert sum(x) == 20 and all(a <= b for a,b in zip(x,m))
    rows = [sum(x[4*i:4*i+4]) for i in range(3)]
    cols = [sum(x[j::4]) for j in range(4)]
    assert all(v % 2 == 0 for v in rows + cols)
    s = tuple((v//2) % 2 for v in rows[1:] + cols[1:])
    tables[s] += 1
    indexed[s] += prod(comb(b,a) for a,b in zip(x,m))
assert len(tables) == 32 and sum(tables.values()) == comb(12,6)
print("q=4 twisted: syndromes, min/max tables, min/max indexed witnesses:",
      len(tables), min(tables.values()), max(tables.values()),
      min(indexed.values()), max(indexed.values()))

# Extend the SAME punctured-grid comparison to q not divisible by 4.
# U=floor(4m/q) on each active cell. If an integral coarse table Z<=U
# has margins 4u,4v, then qZ/4 is a fractional flow below m with
# integral margins qu,qv. Integral transportation gives an indexed witness.
# A coarse deficit d=3-U requires raw deficit q-1-m >= floor(q*d/4).
# If sum(d)>=12 and some d>=2, trim to sum 12 retaining a 2 or 3.
patterns = [(a,b,c) for a in range(13) for b in range(7) for c in range(5)
            if a+2*b+3*c == 12 and b+c > 0 and a+b+c <= 15]
for q in range(3,7):
    least = min(sum(n*(q*d//4) for d,n in enumerate(p,1)) for p in patterns)
    budget = 3*q-9
    assert least > budget
    print("punctured: q, raw budget, minimum required, gap:",
          q, budget, least, least-budget)
# Both the minimum and budget increase by EXACTLY 12 on q -> q+4,
# because every pattern has weight 12. Thus for every q>=3 we either
# have total coarse deficit <=11 (already checked), or every active U>=2.
Z = [[0 if i<2 and j<2 else 2 for j in range(4)] for i in range(4)]
row = list(map(sum,Z))
col = list(map(sum,zip(*Z)))
assert Z[0][0] == 0 and sum(row) == 24 and all(v%4 == 0 for v in row+col)
print("universal coarse witness when all active U>=2:", Z, row, col)
```
