```python
from itertools import combinations
from collections import defaultdict, Counter
from math import gcd
import sympy as sp

S8 = [(0,-1),(3,-1),(-4,0),(0,0),(6,0),(-1,1),(2,1),(0,2)]
S10 = S8 + [(-2,0),(4,0)]
S14 = [(-5,-5),(5,-5),(-1,-2),(1,-2),(-2,-1),(-1,-1),(2,-1),
       (-2,1),(-1,1),(2,1),(-1,2),(1,2),(-5,5),(5,5)]
S16 = S14 + [(-3,-3),(3,3)]
S18 = S16 + [(-3,3),(3,-3)]

for P in (S8,S10,S14,S16,S18):
    n = len(P)
    D = defaultdict(list)
    for i,j in combinations(range(n),2):
        x,y = (P[j][k]-P[i][k] for k in (0,1))
        s = gcd(x,y)
        if x < 0 or (x == 0 and y < 0):
            i,j,x,y = j,i,-x,-y
        D[x//s,y//s].append((i,j,s))
    assert all(len({a*y-b*x for x,y in P}) % 2 == 0 for a,b in D)
    assert sp.det(sp.Matrix([[1,*p] for p in P[:3]])) != 0

    # In a two-chord class both maximum slopes must agree, as must both
    # minima: otherwise an extreme is attained by exactly one spatial pair.
    # Their sum constrains fiber midpoints; their difference constrains widths.
    mid, width, triples, matching = [], [], [], []
    for E in D.values():
        vertices = {v for i,j,s in E for v in (i,j)}
        if len(vertices) == 2*len(E):
            matching.append(E)
        if len(E) == 2 or (len(E) == 3 and len(vertices) == 3):
            i,j,s = E[0]
            k,l,t = E[1]
            r = [0]*n
            for v,c in ((i,-t),(j,t),(k,s),(l,-s)):
                r[v] += c
            if len(E) == 2:
                assert len(vertices) == 4
                mid.append(r)
                w = [0]*n
                for v,c in ((i,t),(j,t),(k,-s),(l,-s)):
                    w[v] += c
                width.append(w)
            else:
                # For three singleton sites on one line, unequal adjacent
                # slopes give three different slopes, each a sole pair.
                triples.append(r)
    W = sp.Matrix(width) if width else sp.zeros(0,n)
    C = sp.Matrix(mid + triples) if mid or triples else sp.zeros(0,n)
    K = C[:,3:].nullspace()
    print(f"S{n}: base classes={len(D)}, two-chord={len(mid)}, "
          f"isolated collinear triples={len(triples)}, width rank={W.rank()}, "
          f"singleton pinned nullity after forced equations={len(K)}")
    if 0 < len(K) <= 3:
        print("  singleton free basis (three initial zeros omitted):",
              [list(v) for v in K])

    for label, supports in (
        ("one triple", [(i,) for i in range(n)]),
        ("two doubles", list(combinations(range(n),2))),
    ):
        passed_width, passed_both = [], []
        for A in supports:
            # Positive widths exactly on A. For two columns the only
            # feasible nonzero rank is one with a strictly positive kernel.
            Kwidth = W[:,list(A)].nullspace()
            feasible = (len(Kwidth) == len(A) or
                        (len(A) == 2 and len(Kwidth) == 1 and
                         Kwidth[0][0]*Kwidth[0][1] > 0))
            if not feasible:
                continue
            passed_width.append(A)
            f = [1]*n
            for i in A:
                f[i] = 3 if len(A) == 1 else 2
            # For these base directions no lifted line contains three
            # points. At each slope N-n_S equals its pair multiplicity.
            if all(sum(f[i]*f[j] for i,j,s in E) % 2 == 0 for E in matching):
                passed_both.append(A)
        print(f"  {label}: {len(supports)} placements -> "
              f"{len(passed_width)} width-feasible -> {len(passed_both)} parity-feasible;",
              "remaining zero-based supports:", passed_both)
```
