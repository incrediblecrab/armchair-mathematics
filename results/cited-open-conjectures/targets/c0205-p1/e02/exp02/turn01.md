```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

def inspect(rows):
    n = len(rows)
    full = (1 << n) - 1
    V = range(n)
    cols = [sum(1 << u for u in V if rows[u] >> v & 1) for v in V]
    deg = [(cols[v].bit_count(), rows[v].bit_count()) for v in V]
    dels = [sum(1 << i for i in c) for d in range(3) for c in combinations(V, d)]

    def reach(adj, u, live, skip=-1):
        seen = todo = 1 << u
        while todo:
            b = todo & -todo
            todo ^= b
            a = b.bit_length() - 1
            new = adj[a] & live & ~seen
            if a == u and skip >= 0:
                new &= ~(1 << skip)
            seen |= new
            todo |= new
        return seen

    passed = 0
    for s in dels:
        live = full ^ s
        u = (live & -live).bit_length() - 1
        passed += (reach(rows, u, live) == live == reach(cols, u, live))
    heavy, redundant, root_required = {}, [], []
    for u in V:
        for v in V:
            if not rows[u] >> v & 1:
                continue
            w = []
            for s in dels:
                if s & ((1 << u) | (1 << v)):
                    continue
                x = reach(rows, u, full ^ s, v)
                if not x >> v & 1:
                    w.append((s, x))
            if not w:
                redundant.append((u, v))
            if deg[u][1] > 3 and deg[v][0] > 3:
                heavy[u, v] = min(w, key=lambda a: (a[0] & 1, a[0])) if w else None
                if w and all(s & 1 for s, _ in w):
                    root_required.append((u, v))
    return passed, len(dels), deg, heavy, redundant, root_required

def splice(rows):
    m = len(rows) - 1
    I = [i for i in range(1, m + 1) if rows[i] & 1]
    O = [i for i in range(1, m + 1) if rows[0] >> i & 1]
    assert len(I) == len(O) == 3
    d = [(rows[i] >> 1) << (side*m) for side in range(2) for i in range(1, m+1)]
    for side in range(2):
        for i, o in zip(I, O):
            d[side*m+i-1] |= 1 << ((1-side)*m+o-1)
    return d

def search(n, t):
    # t high tails and t high heads: equal because every higher semidegree is 4.
    # Their union is all n-1 nonroots; each complement has at least four vertices.
    p = 2*t - (n-1)
    a = t-p
    A = list(range(1, a+1))                  # low out, high in
    B = list(range(a+1, 2*a+1))              # high out, low in
    Z = list(range(2*a+1, n))                # high in and out
    R, C = set(B+Z), set(A+Z)
    V = list(range(n))
    ids = IDPool()
    f = []
    E = {(u,v): ids.id() for u in V for v in V if u != v}
    def exact(lits, d):
        for c in combinations(lits, len(lits)-d+1):
            f.append(list(c))
        for c in combinations(lits, d+1):
            f.append([-i for i in c])
    for u in V:
        exact([E[u,v] for v in V if v != u], 3+(u in R))
        exact([E[v,u] for v in V if v != u], 3+(u in C))

    # Lex leaders for transpositions preserving degree types. Root-incidence
    # bits come first, so root signatures are sorted inside each type.
    order = [(i,j) for v in V[1:] for i,j in [(0,v),(v,0)]]
    order += [(u,v) for u,v in E if u and v]
    for group in (A,B,Z):
        for i,j in combinations(group,2):
            def sw(x):
                return j if x == i else i if x == j else x
            seen = set()
            prev = None
            for u,v in order:
                x,y = E[u,v],E[sw(u),sw(v)]
                if x == y or x in seen:
                    continue
                seen.update((x,y))
                gate = [] if prev is None else [-prev]
                f.append(gate+[x,-y])
                nxt = ids.id()
                f.extend([gate+[x,nxt], gate+[-y,nxt]])
                prev = nxt

    # Every ordered cut after exactly two deletions must have an arc.
    # Cuts with a singleton shore already follow from semidegrees >=3.
    for S in combinations(V,2):
        live = [i for i in V if i not in S]
        for k in range(2,len(live)-1):
            for X in combinations(live,k):
                f.append([E[u,v] for u in X for v in live if v not in X])

    he = [(u,v) for u,v in E if u in R and v in C]
    f.extend(CardEnc.atmost([E[e] for e in he], 2*t-1, vpool=ids,
                            encoding=EncType.seqcounter).clauses)
    for u,w in combinations(sorted(R),2):
        for v,z in combinations(sorted(C-{u,w}),2):
            f.append([-E[u,v],-E[u,z],-E[w,v],-E[w,z]])

    strict = ids.id()
    XX, YY = {}, {}
    for u,v in he:
        e = E[u,v]
        mid = [i for i in V if i not in (u,v)]
        x = {u:e}
        y = {v:e}
        s = {}
        for i in mid:
            x[i],y[i],s[i] = ids.id(),ids.id(),ids.id()
            ls = [x[i],y[i],s[i]]
            f.append([-e]+ls)
            for h in ls:
                f.append([-h,e])
            for h,j in combinations(ls,2):
                f.append([-h,-j])
        f.append([-strict,-s[0]])
        f.append([-e]+[x[i] for i in mid])
        f.append([-e]+[y[i] for i in mid])
        for h,j,k in combinations(s.values(),3):
            f.append([-h,-j,-k])
        for i in x:
            for j in y:
                if i != j and (i,j) != (u,v):
                    f.append([-x[i],-y[j],-E[i,j]])
        XX[u,v], YY[u,v] = x,y

    # Lemma 2.1, for witnesses chosen as in the paper.
    for e,g in combinations(he,2):
        for cond,dirs in ((e[0] == g[0],YY),(e[1] == g[1],XX)):
            if cond:
                for i in dirs[e].keys() & dirs[g].keys():
                    f.append([-dirs[e][i],-dirs[g][i]])

    both = []
    for i in V[1:]:
        b = ids.id()
        both.append(b)
        x,y = E[0,i],E[i,0]
        f.extend([[-b,x],[-b,y],[-x,-y,b]])
    cases = []
    for j in range(4):
        g = ids.id()
        cases.append(g)
        for c in combinations(both,j+1):
            f.append([-g]+[-h for h in c])
        for c in combinations(both,len(both)-j+1):
            f.append([-g]+list(c))

    print("order,type,vars,clauses:",n,(a,a,p),ids.top,len(f),flush=True)
    with Minisat22(bootstrap_with=f) as solver:
        for j,g in enumerate(cases):
            for avoid in (True,False):
                budget = {7:3,8:5,9:10}[n]
                timer = Timer(budget,solver.interrupt)
                timer.start()
                try:
                    ans = solver.solve_limited(assumptions=[g,strict if avoid else -strict],
                                               expect_interrupt=True)
                finally:
                    timer.cancel()
                    timer.join()
                    solver.clear_interrupt()
                print("n,t,intersection,root-avoid,status:",n,t,j,avoid,
                      {True:"SAT",False:"UNSAT",None:"budget"}[ans],flush=True)
                if ans is not True:
                    continue
                model = set(solver.get_model())
                rows = [sum(1 << v for v in V if u != v and E[u,v] in model) for u in V]
                ok,total,deg,h,red,need = inspect(rows)
                assert ok == total and deg.count((3,3)) == 1 and not red
                assert not avoid or not need
                print("verified gadget rows; deletion checks; heavy count; root-required:",
                      rows,(ok,total),len(h),need,flush=True)
                d = splice(rows)
                ok,total,deg,h,red,_ = inspect(d)
                print("splice deletion checks; (3,3) count; redundant arcs:",
                      (ok,total),deg.count((3,3)),red,flush=True)
                if ok == total and (3,3) not in deg and not red:
                    print("COUNTEREXAMPLE splice outmasks:",d,
                          "degrees (in,out):",deg,
                          "heavy witnesses (deleted mask,reachable mask):",h,flush=True)
                    return True
                break
    return False

for n,t in [(7,3),(8,4),(9,5),(9,4)]:
    if search(n,t):
        break
```
