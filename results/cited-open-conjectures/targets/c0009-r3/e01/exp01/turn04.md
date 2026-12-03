```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Still a necessary-condition test for the published seed: no initial red
# edge is fixed. Strengthen it by counting possible path starts. If m
# vertices cannot start a red t-path in either direction inside an interval,
# their induced coloring is itself an avoiding coloring on m vertices.
def formula(n, a, directions):
    edges = list(combinations(range(n), 2))
    B = {e: k for k, e in enumerate(edges, 2)}
    top = 1 + len(B)
    cnf = [[1]]
    def fresh():
        nonlocal top
        top += 1
        return top
    def add(*xs):
        if 1 not in xs:
            cnf.append([x for x in xs if x != -1])

    for i, j, k, l in combinations(range(n), 4):
        add(-B[i,j], -B[j,k], -B[k,l], -B[i,l])
    F = {}
    def start(i, j, t, d):
        if t == 1:
            return 1
        if j-i+1 < t:
            return -1
        key = i,j,t,d
        if key not in F:
            y = F[key] = fresh()
            skip = start(i+d, j-1+d, t, d)
            sub = start(i+1-d, j-d, t-1, 1-d)
            add(-skip, y)
            add(B[i,j], -sub, y)
            add(-y, skip, -B[i,j])
            add(-y, skip, sub)
            add(-y, start(i,j,t-1,d))
        return F[key]

    for v in range(n):
        if 0 in directions:
            add(-start(v,n-1,a,0))
        if 1 in directions:
            add(-start(0,v,a,1))

    def atmost(xs, k):
        nonlocal top
        k -= xs.count(1)
        xs = [x for x in xs if abs(x) != 1]
        if k < 0:
            add()
        elif k < len(xs):
            f = CardEnc.atmost(xs, bound=k, top_id=top,
                               encoding=EncType.totalizer)
            top = max(top, f.nv)
            cnf.extend(f.clauses)

    return edges, B, cnf, start, fresh, add, atmost

# Establish the one-orientation bounds used for pruning, rather than
# assuming the ordered Ramsey conjecture. Reflection gives the other
# one-orientation bound on the same number of vertices.
ordered = {}
for t, m in [(3,7), (4,11), (5,14), (6,18)]:
    _, _, f, *_ = formula(m, t, (0,))
    with Solver(name="cadical195", bootstrap_with=f) as s:
        s.conf_budget(180000)
        r = s.solve_limited()
    print("ordered upper-bound check", (t,m), r, flush=True)
    if r is False:
        ordered[t] = m

def main():
    n, a = 24, 8
    edges, B, f, start, fresh, add, atmost = formula(n,a,(0,1))
    # These are upper bounds from exact Table 8 entries and the turn-2
    # unrestricted UNSAT at (7,21). No numerical lower bound is used here.
    both = {3:7, 4:10, 5:14, 6:17, 7:21}
    for t, m in ordered.items():
        for j in range(m-1,n):
            atmost([-start(v,j,t,0) for v in range(j+1)], m-1)
        for i in range(n-m+1):
            atmost([-start(i,v,t,1) for v in range(i,n)], m-1)

    for t, m in both.items():
        for i in range(n-m+1):
            for j in range(i+m-1,n):
                # If an equally strong single-orientation bound was proved,
                # its counting clauses already imply this bound.
                if ordered.get(t) == m:
                    continue
                pairs = [(start(v,j,t,0), start(i,v,t,1))
                         for v in range(i,j+1)]
                if j-i+1 == m:
                    add(*(x for p in pairs for x in p))
                elif j-i+1 <= m+2 or i == 0 or j == n-1:
                    bad = []
                    for l,r in pairs:
                        if l == -1 or r == -1:
                            bad.append(-max(l,r))
                        else:
                            z = fresh()
                            add(l,r,z)
                            bad.append(z)
                    atmost(bad, m-1)

    # Break only global order reflection: lexicographically compare the
    # boundary edge colors with their reflected partners.
    equal = 1
    for u,v in [(0,j) for j in range(1,n-1)]:
        x,y = B[u,v],B[n-1-v,n-1-u]
        add(-equal,-x,y)
        z = fresh()
        add(-equal,-x,-y,z)
        add(-equal,x,y,z)
        equal = z

    print("strengthened unrestricted 24-vertex test:", len(f), "clauses",
          flush=True)
    with Solver(name="cadical195", bootstrap_with=f) as s:
        begin = monotonic()
        result = None
        while result is None and monotonic()-begin < 242:
            s.conf_budget(12000)
            result = s.solve_limited()
        print("SAT status", result, "conflicts", s.accum_stats()["conflicts"],
              "seconds", round(monotonic()-begin,1), flush=True)
        if result is not True:
            return
        model = set(s.get_model())
        blue = {e for e in edges if B[e] in model}

    cycles = sum(all(e in blue for e in ((i,j),(j,k),(k,l),(i,l)))
                 for i,j,k,l in combinations(range(n),4))
    red = [0,0]
    for v in combinations(range(n),a):
        for d,w in enumerate((v,v[::-1])):
            p = (w[0],w[7],w[1],w[6],w[2],w[5],w[3],w[4])
            red[d] += all(tuple(sorted(e)) not in blue for e in zip(p,p[1:]))
    print("blue edges (all others red)", sorted(blue))
    print("red paths identity/reflection", red, "blue perimeters", cycles)
    assert (red,cycles) == ([0,0],0)

main()
```
