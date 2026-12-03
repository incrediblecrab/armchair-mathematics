```python
from itertools import combinations, permutations, product
from functools import reduce
from math import gcd

n = 5
V = range(n)
pairs = list(combinations(V, 2))
perms = list(permutations(V))
seen = set()
exceptions = 0

def det(rows):
    if not rows:
        return 1
    return sum((-1)**j * a * det([r[:j] + r[j+1:] for r in rows[1:]])
               for j, a in enumerate(rows[0]) if a)

for code in product((0, 1, -1), repeat=len(pairs)):
    if code in seen:
        continue
    R = [[0]*n for _ in V]
    for (i,j), a in zip(pairs, code):
        R[i][j], R[j][i] = a, -a
    orbit = {tuple(R[p[i]][p[j]] for i,j in pairs) for p in perms}
    seen.update(orbit)
    N = [{j for j in V if R[i][j] == 1} for i in V]
    reach = [s | {i} for i,s in enumerate(N)]
    for k in V:
        for i in V:
            if k in reach[i]:
                reach[i].update(reach[k])
    if not all(len(s) == n for s in reach):
        continue
    S = [set().union(*(N[u] for u in N[i])) - {i} - N[i] for i in V]
    M = [tuple(int(j in N[i]) - int(j in S[i]) for j in V) for i in V]
    def MT(y):
        return tuple(sum(y[i]*M[i][j] for i in V) for j in V)
    def dual(y):
        return min(y) >= 0 and max(y) > 0 and max(MT(y)) <= 0
    if any(dual(y) for y in product(range(2), repeat=n)):
        continue
    exceptions += 1
    print("orbit size:", len(orbit), "first:", list(map(sorted,N)),
          "second:", list(map(sorted,S)), "M:", M)
    I = [tuple(int(i==j) for j in V) for i in V]
    D = I + [tuple(-a for a in c) for c in zip(*M)]
    rays = set()
    for rows in combinations(D, n-1):
        v = tuple((-1)**j * det([r[:j] + r[j+1:] for r in rows]) for j in V)
        for y in (v, tuple(-a for a in v)):
            if dual(y):
                g = reduce(gcd, y)
                rays.add(tuple(a//g for a in y))
    print("all primitive extreme rays and slacks:",
          [(y, tuple(-a for a in MT(y))) for y in sorted(rays)])
    k = 2
    while not (ys := [y for y in product(range(k+1), repeat=n) if dual(y)]):
        k += 1
    print("least infinity norm:", k, "minimizers:", ys)
    print("nontrivial proper modules:",
          [B for k in range(2,n) for B in combinations(V,k)
           if all(len({R[i][b] for b in B}) == 1 for i in V if i not in B)])
assert len(seen) == 3**10 and exceptions == 1
```
