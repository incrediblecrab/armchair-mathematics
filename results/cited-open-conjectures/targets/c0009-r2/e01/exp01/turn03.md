```python
from itertools import combinations, permutations
from multiprocessing import get_context
from math import comb

# Check whether the K8 endpoint obstruction alone excludes all C5 orders.
# p orders the labels by first occurrence; q by last occurrence, latest first.
V = range(5)
orders = list(permutations(V))
red_pairs = [(i, (i+2) % 5) for i in V]
def isblue(i, j):
    return (i-j) % 5 in (1, 4)

def passes(p, q):
    for pair in red_pairs:
        first = min(pair, key=p.index)
        last = min(pair, key=q.index)
        if any(not isblue(x, last) for x in p[:p.index(first)]):
            return False
        if any(not isblue(x, first) for x in q[:q.index(last)]):
            return False
    return True

hist = [sum(passes(p, q) for q in orders) for p in orders if p[0] == 0]
print("K8 endpoint test only: surviving last orders for each of the 24 first orders:",
      hist, flush=True)

# Seek an explicit matching lower certificate at the same (a,b), instead of
# relying on Table 8. First try all contiguous-class pentagon orders on 19.
P = (0, 8, 1, 7, 2, 6, 3, 5, 4)
orient = (P, tuple(8-x for x in P))
def certify(n, blue):
    edges = sorted(blue)
    def red(i, j):
        return (min(i,j), max(i,j)) not in blue
    counts = [sum(all(red(s[i],s[j]) for i,j in zip(p,p[1:]))
                  for s in combinations(range(n),9)) for p in orient]
    tri = sum(all(e in blue for e in combinations(t,2))
              for t in combinations(range(n),3))
    print("n =", n, "blue edges =", len(edges), "forward/reflected =", counts,
          "on", comb(n,9), "subsets; triangles =", tri, "on", comb(n,3),
          "triples", flush=True)
    assert counts == [0,0] and tri == 0
    print("Ordered blue edge list:", edges, flush=True)

def avoids(w):
    n = len(w)
    f = [[0]*n for _ in w]
    r = [[0]*n for _ in w]
    for gap in range(1,n):
        for i in range(n-gap):
            j = i+gap
            if not isblue(w[i],w[j]):
                f[i][j] = 1 + max((r[k][j] for k in range(i+1,j)), default=0)
                r[i][j] = 1 + max(f[i][i+1:j], default=0)
                if max(f[i][j],r[i][j]) >= 8:
                    return False
    return True

def block_search():
    tested = 0
    for cuts in combinations(range(1,19),4):
        s = tuple(b-a for a,b in zip((0,)+cuts,cuts+(19,)))
        if any(s[i]+s[j] > 8 for i,j in red_pairs):
            continue
        for p in orders:
            if p[0] != 0:
                continue
            w = tuple(x for x in p for _ in range(s[x]))
            tested += 1
            if avoids(w):
                print("19-vertex word:", w, "block profiles/orders tried:", tested)
                certify(19,{(i,j) for i,j in combinations(range(19),2)
                            if isblue(w[i],w[j])})
                return True
    print("No contiguous-class order at 19 among",tested,"profiles/orders",flush=True)
    return False

def lower_sat():
    from pysat.formula import IDPool
    from pysat.solvers import Solver
    from pysat.card import CardEnc
    n = 19
    vs = range(n)
    pairs = list(combinations(vs,2))
    pool = IDPool()
    B = {e: pool.id() for e in pairs}
    cnf = [[-B[i,j],-B[i,k],-B[j,k]] for i,j,k in combinations(vs,3)]
    def either(a,b):
        t = pool.id()
        cnf.extend(([-a,t],[-b,t],[a,b,-t]))
        return t
    for i in vs:
        xs = [B[e] for e in pairs if i in e]
        cnf.extend(CardEnc.atmost(xs,8,vpool=pool).clauses)
    for start in (True,False):
        cur = {p:-x for p,x in B.items()}
        lo, hi = 0,n-1
        for t in range(7):
            col = start != bool(t%2)
            scans = ([[(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1)]
                     if col else
                     [[(i,j) for j in range(hi,i,-1)] for i in range(lo,hi)])
            nxt = {}
            for scan in scans:
                seen = cur[scan[0]]
                for p in scan[1:]:
                    x = cur[p]
                    if t == 6:
                        cnf.append([-seen,-x])
                    else:
                        nxt[p] = -either(-seen,-x)
                    seen = either(seen,x)
            cur = nxt
            lo += int(col)
            hi -= int(not col)
    with Solver(name="cadical195", bootstrap_with=cnf) as solver:
        sat = solver.solve()
        print("Independent 19-vertex SAT:", sat, flush=True)
        if sat:
            model = set(solver.get_model())
            certify(n,{e for e in pairs if B[e] in model})

if not block_search():
    job = get_context("fork").Process(target=lower_sat)
    job.start()
    job.join(210)
    if job.is_alive():
        job.terminate()
        job.join()
        print("19-vertex lower certificate search timed out; Table 8 gives the lower bound.")
    elif job.exitcode != 0:
        print("19-vertex certificate run failed with exit code", job.exitcode)
```
