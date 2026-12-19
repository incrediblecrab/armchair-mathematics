```python
from itertools import combinations
from multiprocessing import get_context
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def unrestricted(m):
    n = 20
    V = range(n)
    pairs = list(combinations(V, 2))
    pool = IDPool()
    B = {e: pool.id() for e in pairs}
    cnf = []
    def edge(i, j):
        return B[min(i, j), max(i, j)]
    def atmost(xs, k):
        cnf.extend(CardEnc.atmost(xs, k, vpool=pool, encoding=EncType.seqcounter).clauses)
    def either(a, b):
        t = pool.id()
        cnf.extend(([-a, t], [-b, t], [a, b, -t]))
        return t
    def both(a, b):
        return -either(-a, -b)

    for i, j, k in combinations(V, 3):
        cnf.append([-edge(i,j), -edge(i,k), -edge(j,k)])

    # d_blue(v) + deficit(v) = 8. The sum of deficits fixes the edge count.
    deficits = []
    for v in V:
        d = [pool.id() for _ in range(4)]
        deficits.extend(d)
        cnf.extend(([-d[j+1], d[j]] for j in range(3)))
        inc = [edge(v,u) for u in V if u != v]
        cnf.extend(CardEnc.equals(inc + d, 8, vpool=pool).clauses)
    cnf.extend(CardEnc.equals(deficits, 160-2*m, vpool=pool).clauses)

    # Valid shortcut for a degree-eight vertex v: its neighborhood is a
    # red K8. Any y left of its first member must be blue to its last;
    # any y right of its last must be blue to its first.
    for v in V:
        ns = [u for u in V if u != v]
        first, last = {}, {}
        for order, extremes in ((ns, first), (ns[::-1], last)):
            seen = None
            for u in order:
                x = edge(v,u)
                extremes[u] = x if seen is None else both(x,-seen)
                seen = x if seen is None else either(seen,x)
        for i,j in combinations(ns,2):
            guard = [deficits[4*v], -first[i], -last[j]]
            for y in range(i):
                cnf.append(guard + [edge(y,j)])
            for y in range(j+1,n):
                cnf.append(guard + [edge(i,y)])

    # Exact compact encoding of both red-path orientations. In a pass, an
    # edge survives iff it is red/still present AND there is an earlier
    # present edge in the same scan. After seven passes a surviving edge
    # extends backwards to nine vertices. Conversely, in an embedded path
    # each pass can remove only the outermost edge of the remaining path,
    # leaving its innermost edge after seven matching passes.
    for start_columns in (True, False):
        cur = {p:-B[p] for p in pairs}
        lo, hi = 0, n-1
        misses = []
        for step in range(7):
            columns = start_columns != bool(step % 2)
            scans = ([[(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1)]
                     if columns else
                     [[(i,j) for j in range(hi,i,-1)] for i in range(lo,hi)])
            nxt = {}
            for scan in scans:
                seen = cur[scan[0]]
                for p in scan[1:]:
                    x = cur[p]
                    if step == 6:
                        cnf.append([-seen,-x])
                    else:
                        nxt[p] = both(seen,x)
                    seen = either(seen,x)
                misses.append(-seen)
            cur = nxt
            if columns:
                lo += 1
            else:
                hi -= 1
        assert len(misses) == 112
        # Each productive scan deletes exactly one of the 190-m red edges.
        atmost(misses, m-78)

    with Solver(name="cadical195", bootstrap_with=cnf) as solver:
        print("Unrestricted blue edges", m, "variables", pool.top,
              "clauses", len(cnf), flush=True)
        sat = solver.solve()
        print("Unrestricted result", m, "SAT" if sat else "UNSAT",
              solver.accum_stats(), flush=True)
        if sat:
            model = set(solver.get_model())
            blue = {e for e in pairs if B[e] in model}
            def red(i,j):
                return (min(i,j),max(i,j)) not in blue
            p = (0,8,1,7,2,6,3,5,4)
            counts = [sum(all(red(s[i],s[j]) for i,j in zip(q,q[1:]))
                          for s in combinations(V,9))
                      for q in (p,tuple(8-i for i in p))]
            triangles = sum(all(e in blue for e in combinations(s,2))
                            for s in combinations(V,3))
            print("BLUE EDGE LIST", sorted(blue), "forward/reflected", counts,
                  "blue triangles", triangles, flush=True)
            assert len(blue) == m and counts == [0,0] and triangles == 0

ctx = get_context("fork")
for m in (78,79,80):
    job = ctx.Process(target=unrestricted, args=(m,))
    job.start()
    job.join(80)
    if job.is_alive():
        job.terminate()
        job.join()
        print("Unrestricted result", m, "TIMEOUT; not an UNSAT result", flush=True)
    elif job.exitcode != 0:
        print("Unrestricted run failed", m, "exit code", job.exitcode, flush=True)
```
