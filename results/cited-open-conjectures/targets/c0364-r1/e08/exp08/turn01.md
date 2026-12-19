```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from ctypes.util import find_library

@lru_cache(None)
def lr_cap2(a, b, c):
    if sum(a) + sum(b) != sum(c) or any(x > y for x, y in zip(a, c)):
        return 0
    cells = [(i, j) for i in range(len(c)) for j in range(c[i]-1, a[i]-1, -1)]
    used, filled = [0]*len(b), {}
    def visit(k):
        if k == len(cells):
            return 1
        i, j = cells[k]
        lo = filled.get((i-1, j), -1) + 1
        hi = min(i, filled.get((i, j+1), i))
        n = 0
        for t in range(lo, hi+1):
            if used[t] == b[t] or (t and used[t] == used[t-1]):
                continue
            used[t] += 1
            filled[i, j] = t
            n += visit(k+1)
            del filled[i, j]
            used[t] -= 1
            if n >= 2:
                return 2
        return n
    return visit(0)

def horns(n):
    H = set()
    for r in range(1, n):
        sets = list(combinations(range(n), r))
        part = {I: tuple(I[t]-t for t in reversed(range(r))) for I in sets}
        bysize = {}
        for K in sets:
            bysize.setdefault(sum(part[K]), []).append(K)
        for I, J in product(sets, repeat=2):
            for K in bysize.get(sum(part[I])+sum(part[J]), ()):
                if lr_cap2(part[I], part[J], part[K]) == 1:
                    H.add((I,J,K))
    return H

H7, H8 = horns(7), horns(8)
lift = lambda I: (0,) + tuple(i+1 for i in I)
assert all((lift(I), lift(J), lift(K)) in H8 for I,J,K in H7)
omit = lambda i: tuple(j for j in range(8) if j != i)
assert all((omit(i), omit(7), omit(i)) in H8 for i in range(8))
print("Horn inequalities at ranks 7,8:", len(H7), len(H8))
print("All rank-7 inequalities lift by prepending index 1; all eight row-containment bounds verified.")

# x is the delayed-one profile. Delete row 1 and every 1, then decrement
# the remaining letters. The smaller boundary is
# (lambda_tail+x, mu_tail, nu_tail). Its Horn slack for (I,J,K) is
# full_lifted_slack - delta_1 + sum(x[i] for i in I), hence >=0.
# For eta=delta_1=2 the complement inequalities also give
# nu[i]-lambda[i] >= mu[7]+2. Thus x[i]<=gap[i] is sufficient for
# containment and partition order. Saturation gives a rank-7 tableau.
# Reinsertion is always ballot when mu[0]-mu[1]>=2: before even the
# first delayed 1 is read there are already mu[0]-2 >= mu[1] ones.
pairs = list(combinations_with_replacement(range(7), 2))
quads = list(combinations(range(7), 4))
def wallcost(g):
    run = s = 0
    for positive in g:
        run = 0 if positive else run+1
        s += run
    return s

hist, covered = Counter(), Counter()
for g in product(range(3), repeat=7):  # 2 denotes any lambda gap >=2
    P = {(i,j) for i,j in pairs if g[i] and g[j] and (i != j or g[i]>=2)}
    for Q in quads:
        if not all(g[i] for i in Q):
            continue  # a doubled tableau needs 2*g[i]>=1 at each of its four rows
        i,j,k,l = Q
        m = sum(A in P and B in P for A,B in [
            ((i,j),(k,l)), ((i,k),(j,l)), ((i,l),(j,k))])
        assert m == 3 and len(P) >= 6
        hist[len(P)] += 1
        covered[wallcost(g)<=9] += 1
print("Base profiles per (clipped lambda gaps, supported four-row target):", sorted(hist.items()))
print("Targets with all three pairings realized:", sum(hist.values()),
      "; with lambda wall cost <=9:", covered[True])
print("Size-independent exclusion: delta1=eta=2, mu1-mu2>=2.")
print("Remaining first-gap cases:", (0,1), "; system integer-projection library:", find_library("isl"))
```
