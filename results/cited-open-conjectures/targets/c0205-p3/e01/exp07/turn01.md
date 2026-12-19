```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4

V = tuple(range(8))
E = [(u, v) for u in V for v in V if u != v]
O = (0, 1, 2)

def cap_solver(I):
    # Necessary conditions, independent of the number and masks of later bags.
    s = Glucose4()
    ids = {e: i + 1 for i, e in enumerate(E)}
    top = len(E)
    def fresh():
        nonlocal top
        top += 1
        return top
    def atleast(xs, k, guard=()):
        for c in combinations(xs, len(xs) - k + 1):
            s.add_clause([*guard, *c])

    high = [fresh() for u in V]
    for u in V:
        out = [ids[u,v] for v in V if v != u]
        inc = [ids[v,u] for v in V if v != u]
        atleast(out, 3 - (u in O))
        atleast(inc, 3 - (u in I))
        atleast(out, 4 - (u in O), [-high[u]])
        atleast(inc, 4 - (u in I), [high[u]])
    classes = defaultdict(list)
    for u in V:
        classes[u in I, u in O].append(u)
    for cl in classes.values():
        for u,v in zip(cl,cl[1:]):
            s.add_clause([-high[v],high[u]])

    # Every cap subset must have three distinct global external neighbors
    # in either direction. A matching supplies one per relevant port.
    for t in range(2, 9):
        for U in combinations(V,t):
            W = [v for v in V if v not in U]
            for ports,rev in ((O,False),(I,True)):
                budget = 2 - len(set(ports).intersection(U))
                if budget < 0:
                    continue
                for cut in combinations(W,min(budget,len(W))):
                    s.add_clause([ids[(v,u) if rev else (u,v)]
                                  for u in U for v in W if v not in cut])

    # In a minimal chain, no internal arc can have three disjoint
    # bypasses already inside its own cap. Encode its endpoint separator.
    for u,v in E:
        e = ids[u,v]
        L = {w:fresh() for w in V}
        Z = {w:fresh() for w in V}
        s.add_clause([L[u]])
        s.add_clause([-L[v]])
        s.add_clause([-Z[u]])
        s.add_clause([-Z[v]])
        for w in V:
            s.add_clause([-Z[w],-L[w]])
        for a,b,c in combinations([w for w in V if w not in (u,v)],3):
            s.add_clause([-Z[a],-Z[b],-Z[c]])
        for a,b in E:
            if (a,b) != (u,v) and a != v and b != u:
                s.add_clause([-e,-ids[a,b],-L[a],L[b],Z[b]])
    return s,ids

def rows(arcs,N):
    g = [0]*N
    for u,v in arcs:
        g[u] |= 1<<v
    return g

def reach(g,seed,allowed,target=0):
    seen = todo = seed
    while todo:
        b = todo & -todo
        new = g[b.bit_length()-1] & allowed & ~seen
        if new & target:
            return seen | new
        seen |= new
        todo = (todo ^ b) | new
    return seen

N = 16
A = (1<<N)-1
alive = [A ^ sum(1<<w for w in cut)
         for t in range(3) for cut in combinations(range(N),t)]
def evaluate(arcs):
    g = rows(arcs,N)
    h = rows(((v,u) for u,v in arcs),N)
    assert all(min(g[u].bit_count(),h[u].bit_count()) >= 3 and
               max(g[u].bit_count(),h[u].bit_count()) > 3 for u in range(N))
    for mask in alive:
        seed = mask & -mask
        if reach(g,seed,mask) != mask or reach(h,seed,mask) != mask:
            return None
    bad = []
    for u,v in arcs:
        if u//8 != v//8 or min(g[u].bit_count(),h[v].bit_count()) == 3:
            continue
        x,y = 1<<u,1<<v
        g[u] ^= y
        if all(reach(g,x,m,y) & y for m in alive if (m & (x|y)) == (x|y)):
            bad.append((u,v))
        g[u] |= y
    return sorted(bad)

best = None
for overlap in range(4):
    I = tuple(range(overlap)) + tuple(range(3,6-overlap))
    s,ids = cap_solver(I)
    masks = []
    status = "sample limit"
    deadline = monotonic()+42
    for _ in range(12):
        if monotonic() >= deadline:
            status = "time limit"
            break
        timer = Timer(max(0.01,deadline-monotonic()),s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
        if ans is not True:
            status = "exhausted" if ans is False else "time limit"
            break
        m = set(s.get_model())
        cap = tuple(e for e in E if ids[e] in m)
        masks.append(cap)
        s.add_clause([-i if i in m else i for i in ids.values()])
    s.delete()
    hist = Counter()
    for cap in masks:
        # Right cap is the transpose; enumerate all 36 asymmetric wirings.
        base = list(cap) + [(8+v,8+u) for u,v in cap]
        for po in permutations(O):
            for pi in permutations(I):
                arcs = base + [(a,8+b) for a,b in zip(O,po)] + [(8+a,b) for a,b in zip(I,pi)]
                bad = evaluate(arcs)
                hist["not3" if bad is None else len(bad)] += 1
                if bad is not None and (best is None or len(bad)<best[0]):
                    best = (len(bad),rows(cap,8),O,I,po,pi,bad)
    print("port overlap",overlap,"local masks",len(masks),status,
          "two-cap histogram",dict(hist),"best so far",best,flush=True)
```
