```python
from itertools import combinations_with_replacement
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

m = 32
# Eleven cyclic zero-gaps of length at most 3 sum to 32:
# ten gaps of 3 and one of 2. Hence every 21-mask is a rotation of H.
H = set(range(m)) - set(range(0, 31, 3))
assert len(H) == 21 and all(not all((i+j)%m in H for j in range(3)) for i in range(m))
def negedge(*xs):
    return tuple(sorted({-(x % m + 1) for x in xs}))
base = {negedge(t,t+1,t+2) for t in range(m)}
def maximize(clauses):
    for k in range(21,-1,-1):
        card = CardEnc.atleast(list(range(1,m+1)), bound=k, encoding=EncType.seqcounter)
        with Solver(name='g4', bootstrap_with=list(clauses)+card.clauses) as sol:
            if sol.solve():
                pos = set(sol.get_model())
                return [i for i in range(m) if i+1 in pos]

# If row r has mask H, B3(dg, r+ug, r+vg) bounds row 2r
# for each pinned d. A rotation of H or a low-coordinate carry only
# rotates the target mask, preserving the optimum.
for pins in [(1,), (2,), (1,2)]:
    clauses = set(base)
    sumsizes = []
    for d in pins:
        T = {u for u in H if (u+d)%m in H}
        sums = {(u+v)%m for u in T for v in T}
        sumsizes.append(len(sums))
        clauses.update(negedge(s,s+d) for s in sums)
    best = maximize(clauses)
    print("double-row relaxation",pins,"sumset sizes",sumsizes,"max",len(best),"witness",best)

# Also compute the exact largest pinned zero row that is cube-free
# internally and compatible with the 21-mask for every cube having
# two generators in the zero row and the third in H.
Z = set(base) | {(2,), (3,)}
for a,b,c in combinations_with_replacement(range(m),3):
    Z.add(negedge(a,b,c,a+b,a+c,b+c,a+b+c))
for a,b in combinations_with_replacement(range(m),2):
    if any((u+a)%m in H and (u+b)%m in H and (u+a+b)%m in H for u in H):
        Z.add(negedge(a,b,a+b))
best = maximize(Z)
print("zero-row relaxation max",len(best),"witness",best)
```
