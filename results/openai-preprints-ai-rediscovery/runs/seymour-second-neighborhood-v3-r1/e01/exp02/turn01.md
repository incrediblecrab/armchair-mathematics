```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import reduce
from math import gcd

def det(A):
    if not A:
        return 1
    return sum((-1)**j * a * det([r[:j] + r[j+1:] for r in A[1:]])
               for j, a in enumerate(A[0]) if a)

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def certificates(M):
    n = len(M)
    I = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    D = I + [tuple(-a for a in c) for c in zip(*M)]
    def dual(y):
        return any(y) and all(dot(d, y) >= 0 for d in D)
    for k in range(1, n+1):
        for S in combinations(range(n), k):
            y = tuple(int(i in S) for i in range(n))
            if dual(y):
                return "dual", y
    # An extreme ray of the pointed dual cone has n-1 independent active rows.
    for rows in combinations(D, n-1):
        v = tuple((-1)**j * det([r[:j]+r[j+1:] for r in rows]) for j in range(n))
        for y in (v, tuple(-a for a in v)):
            if dual(y):
                g = reduce(gcd, y)
                return "dual", tuple(a//g for a in y)
    # The primal polyhedron x >= 1, Mx >= 1 is pointed. Check its vertices.
    A = I + list(M)
    for rows in combinations(A, n):
        d = det(rows)
        if not d:
            continue
        v = tuple(det([r[:j]+(1,)+r[j+1:] for r in rows]) for j in range(n))
        x = tuple(a if d > 0 else -a for a in v)
        if all(dot(r, x) >= abs(d) for r in A):
            return "primal", x
    raise AssertionError("Neither certificate found")

for n in range(1, 6):
    V = range(n)
    pairs = list(combinations(V, 2))
    perms = list(permutations(V))
    seen = set()
    classes = strong = labelled = tournaments = 0
    hist = Counter()
    for code in product((0, 1, -1), repeat=len(pairs)):
        if code in seen:
            continue
        R = [[0]*n for _ in V]
        for (i,j), a in zip(pairs, code):
            R[i][j], R[j][i] = a, -a
        orbit = {tuple(R[p[i]][p[j]] for i,j in pairs) for p in perms}
        seen.update(orbit)
        classes += 1
        N = [{j for j in V if R[i][j] == 1} for i in V]
        reach = [{i} | N[i] for i in V]
        for k in V:
            for i in V:
                if k in reach[i]:
                    reach[i].update(reach[k])
        if not all(len(s) == n for s in reach):
            continue
        strong += 1
        labelled += len(orbit)
        tournaments += int(0 not in code)
        S = [set().union(*(N[u] for u in N[i])) - N[i] - {i} for i in V]
        M = [tuple(int(j in N[i]) - int(j in S[i]) for j in V) for i in V]
        kind, v = certificates(M)
        if kind == "dual":
            assert min(v) >= 0 and max(v) > 0
            assert all(sum(v[i] for i in V if j in N[i]) <=
                       sum(v[i] for i in V if j in S[i]) for j in V)
        else:
            assert min(v) >= 1 and all(dot(row, v) >= 1 for row in M)
            print("PRIMAL", n, code, v, flush=True)
        hist[(kind, max(v), sum(a != 0 for a in v))] += 1
    assert len(seen) == 3**len(pairs)
    print(f"n={n} classes={classes} strong_classes={strong} strong_labelled={labelled}"
          f" strong_tournament_classes={tournaments} certificates={sorted(hist.items())}")
```
