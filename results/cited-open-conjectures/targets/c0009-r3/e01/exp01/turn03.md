```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver

# Every one-way repair of the missing 24-vertex seed satisfies this relaxation.
# Split each forbidden path at its middle, propagating from both ends.
def run():
    n, a = 24, 8
    edges = list(combinations(range(n), 2))
    blue = {e: k for k, e in enumerate(edges, 2)}
    top = 1 + len(edges)
    cnf = [[1]]
    def fresh():
        nonlocal top
        top += 1
        return top
    def add(*xs):
        if 1 not in xs:
            cnf.append([x for x in xs if x != -1])

    # For each diagonal i<k, blue two-edge paths between i,k cannot
    # exist on both open arcs of the cyclic order. This does not depend
    # on the diagonal's color.
    arc = {e: fresh() for e in edges}
    for i, j, k in combinations(range(n), 3):
        add(-blue[i,j], -blue[j,k], arc[i,k])
        add(-blue[i,k], -blue[j,k], -arc[i,j])
        add(-blue[i,k], -blue[i,j], -arc[j,k])

    state = {}
    def F(out, i, j, t, d):
        if t == 1:
            return 1
        if not (0 <= i < j < n):
            return -1
        if not out and j-i+1 < t:
            return -1
        if out:
            left, right = (t+1)//2, t//2
            if d:
                left, right = right, left
            if i+1 < left or n-j < right:
                return -1
        key = out, i, j, t, d
        if key in state:
            return state[key]
        y = state[key] = fresh()
        if out:
            # Path ends at i (d=0) or j (d=1); all other vertices
            # lie in [0,i] or [j,n]. Build it by appending its last edge.
            skip = F(out, i-d, j+1-d, t, d)
            sub = F(out, i-1+d, j+d, t-1, 1-d)
        else:
            # Path starts at i (d=0) or j (d=1), entirely in [i,j].
            skip = F(out, i+d, j-1+d, t, d)
            sub = F(out, i+1-d, j-d, t-1, 1-d)
        b = blue[i,j]
        add(-skip, y)
        add(b, -sub, y)
        add(-y, skip, -b)
        add(-y, skip, sub)
        add(-y, F(out, i, j, t-1, d))
        return y

    for i, j in edges:
        for d in (0, 1):
            # Prefix ending at an endpoint, previously coming from
            # strictly beyond the opposite endpoint.
            for t in (3, 4, 5):
                pre = F(True, i-d, j+1-d, t, d)
                post = F(False, i+1-d, j-d, a-t, 1-d)
                add(-pre, blue[i,j], -post)
                if t >= 4:
                    # Same cut sharing a vertex instead of a joining edge.
                    tail = F(False, i, j, a+1-t, d)
                    add(-pre, -tail)

    print("a=8 n=24; variables", top, "clauses", len(cnf), flush=True)
    with Solver(name="cadical195", bootstrap_with=cnf) as s:
        start = monotonic()
        result = None
        while monotonic()-start < 267 and result is None:
            s.conf_budget(18000)
            result = s.solve_limited()
        print("result", result, "conflicts", s.accum_stats()["conflicts"],
              "seconds", round(monotonic()-start, 1), flush=True)
        if result is not True:
            return
        positive = set(s.get_model())
        B = {e for e in edges if blue[e] in positive}

    def isblue(u,v):
        return (min(u,v), max(u,v)) in B
    cycles = sum(isblue(i,j) and isblue(j,k) and isblue(k,l) and isblue(l,i)
                 for i,j,k,l in combinations(range(n), 4))
    red = [0,0]
    for v in combinations(range(n), a):
        for d, w in enumerate((v, v[::-1])):
            p = (w[0],w[7],w[1],w[6],w[2],w[5],w[3],w[4])
            red[d] += all(not isblue(x,y) for x,y in zip(p,p[1:]))
    print("blue edges", sorted(B))
    print("red paths identity/reflection", red, "blue perimeters", cycles)
    assert red == [0,0] and cycles == 0

run()
```
