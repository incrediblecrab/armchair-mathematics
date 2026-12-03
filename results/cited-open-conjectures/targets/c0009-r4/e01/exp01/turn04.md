```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Cadical195

def compositions(d, b):
    if b == 1:
        yield (d,)
    else:
        for i in range(d+1):
            for tail in compositions(d-i, b-1):
                yield (i,)+tail

def partitions(a, b, n):
    L = a-1
    ss = [tuple(L-d for d in ds) for ds in compositions(b*L-n, b)
          if max(ds) < L and ds <= ds[::-1]]
    return sorted(ss, key=lambda s: (max(s)-min(s), s))

def verify(sizes, mats, a):
    b, n = len(sizes), sum(sizes)
    starts = [sum(sizes[:i]) for i in range(b)]
    reach = mats[0][:]
    for M in mats[1:]:
        rr = []
        for mask in reach:
            v = 0
            for j, row in enumerate(M):
                if mask >> j & 1:
                    v |= row
            rr.append(v)
        reach = rr
    closing = [((1 << sizes[-1])-1) ^ r for r in reach]
    blue = [[False]*n for _ in range(n)]
    for u, v in combinations(range(b), 2):
        M = mats[u] if v == u+1 else closing if (u,v)==(0,b-1) else [-1]*sizes[u]
        for x in range(sizes[u]):
            for y in range(sizes[v]):
                i, j = starts[u]+x, starts[v]+y
                blue[i][j] = blue[j][i] = bool((M[x] >> y) & 1)

    # Count embeddings by their ordered outer endpoints, with exact Python integers.
    cols = [[0, 1]+[0]*(n-1) for _ in range(n)]
    F, G = [0]*(n+1), [0]*(n+1)
    for i in reversed(range(n)):
        row = [0, 1]+[0]*(n-1)
        for j in range(i+1, n):
            if not blue[i][j]:
                for k in range(j-i+1, 1, -1):
                    f, g = cols[j][k-1], row[k-1]
                    row[k] += f
                    cols[j][k] += g
                    F[k] += f
                    G[k] += g
    L = max(k for k in range(2,n+1) if F[k]+G[k])
    # Choose the least vertex, count all increasing blue paths of b vertices,
    # then require the actual closing edge (independent of clique reachability).
    cycles = 0
    for i in range(n):
        p = [int(j == i) for j in range(n)]
        for _ in range(b-1):
            p = [sum(p[k] for k in range(i,j) if blue[k][j]) for j in range(n)]
        cycles += sum(c for j,c in enumerate(p) if blue[i][j])
    assert L < a and F[a] == G[a] == cycles == 0
    return dict(sizes=sizes, adjacent=mats, closing=closing, N=n, L=L,
                red_at_L=(F[L],G[L]), red_at_a=(F[a],G[a]), blue_cycles=cycles)

def test(sizes, a, budget):
    b, n = len(sizes), sum(sizes)
    B = [list(range(sum(sizes[:i]), sum(sizes[:i+1]))) for i in range(b)]
    with Cadical195() as sol:
        nv = 1
        sol.add_clause([1])
        def new():
            nonlocal nv
            nv += 1
            return nv
        def add(*c):
            if 1 not in c:
                sol.add_clause([x for x in c if x != -1])

        # red literal: +1 for fixed red, -1 for fixed blue, -edge otherwise.
        red = [[1]*n for _ in range(n)]
        for u,v in combinations(range(b), 2):
            for i in B[u]:
                for j in B[v]:
                    red[i][j] = -new() if v==u+1 or (u,v)==(0,b-1) else -1

        # A true reachability implication suffices; exact reachability is always
        # an admissible assignment when the blue coloring avoids the cycle.
        for x in B[0]:
            path = [-red[x][y] for y in B[1]]
            for u in range(1, b-1):
                nxt = []
                for z in B[u+1]:
                    r = new() if u < b-2 else red[x][z]
                    for y, t in zip(B[u], path):
                        add(-t, red[y][z], r)
                    nxt.append(r)
                path = nxt

        # Lower-bound literals for the row/column endpoint maxima at threshold k.
        # Combine old OR (edge_red AND other); forbid threshold a.
        def step(old, edge, other, k):
            if k == a:
                add(-edge, -other)
                return -1
            if old == 1 or other == -1 or edge == -1:
                return old
            if edge == 1:
                term = other
            elif other == 1:
                term = edge
            else:
                term = None
            if term == 1:
                return 1
            if term is not None and (old == -1 or old == term):
                return term
            if old in (edge, other):
                return old
            z = new()
            add(-old, z)
            add(-edge, -other, z)
            return z

        diag = [1,1]+[-1]*(a-1)
        cols = [diag]*n
        for i in reversed(range(n)):
            row = diag
            for j in range(i+1, n):
                e = red[i][j]
                if e == -1:
                    continue
                prev, col = row, cols[j]
                row, nxt = prev[:], col[:]
                for k in range(2, min(j-i+1, a)+1):
                    row[k] = step(prev[k], e, col[k-1], k)
                    nxt[k] = step(col[k], e, prev[k-1], k)
                cols[j] = nxt

        sol.conf_budget(budget)
        ok = sol.solve_limited()
        if ok is not True:
            return ("UNSAT" if ok is False else "UNKNOWN"), None
        pos = set(sol.get_model())
        mats = [[sum(int(-red[i][j] in pos) << t for t,j in enumerate(B[u+1]))
                 for i in B[u]] for u in range(b-1)]
        return "SAT", verify(sizes, mats, a)

start = monotonic()
for a,b in ((9,3),(7,4)):
    n = (a-1)*(2*b-1)//2-1
    statuses = Counter()
    for s in partitions(a,b,n):
        verdict, cert = test(s,a,12000)
        statuses[verdict] += 1
        if cert:
            print("one vertex below conjecture:", (a,b), cert, flush=True)
            break
    print("near-threshold searches", (a,b), dict(statuses), flush=True)

for a,b in ((9,3),(7,4),(10,3),(8,4),(7,5),(11,3),(9,4),(6,6),
            (8,5),(12,3),(10,4),(7,6),(13,3),(9,5),(8,6),(11,4),
            (14,3),(12,4),(7,8),(10,5),(15,3),(9,6),(8,8)):
    n = (a-1)*(2*b-1)//2
    ss = partitions(a,b,n)
    statuses = Counter()
    for s in ss:
        if monotonic()-start >= 244:
            break
        verdict, cert = test(s, a, 4000)
        statuses[verdict] += 1
        if cert:
            print("COUNTEREXAMPLE:", (a,b), cert, flush=True)
            break
    print("at conjectured N:", (a,b,n), "partition orbits", len(ss),
          "tested", dict(statuses), "seconds", round(monotonic()-start,1), flush=True)
    if statuses["SAT"] or monotonic()-start >= 244:
        break
```
