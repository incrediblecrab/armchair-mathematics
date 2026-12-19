```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.solvers import Minisat22

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def audit(rows):
    n = len(rows)
    V = range(n)
    full = (1 << n) - 1
    assert all(0 <= row <= full and not (row >> i & 1) for i, row in enumerate(rows))
    cols = [sum(1 << u for u in V if rows[u] >> v & 1) for v in V]
    deg = [(cols[i].bit_count(), rows[i].bit_count()) for i in V]
    arcs = [(u, v) for u in V for v in bits(rows[u])]
    witnesses = {e: [] for e in arcs}
    def reach(adj, start, live, skip=-1):
        seen = todo = 1 << start
        while todo:
            b = todo & -todo
            todo ^= b
            i = b.bit_length() - 1
            new = adj[i] & live & ~seen
            if i == start and skip >= 0:
                new &= ~(1 << skip)
            todo |= new
            seen |= new
        return seen
    passed = total = 0
    for d in range(3):
        for S in combinations(V, d):
            s = sum(1 << i for i in S)
            live = full ^ s
            u = next(bits(live))
            total += 1
            passed += (reach(rows, u, live) == live == reach(cols, u, live))
            for u, v in arcs:
                if ((1 << u) | (1 << v)) & s:
                    continue
                x = reach(rows, u, live, v)
                if not x >> v & 1:
                    witnesses[u, v].append((s, x))
    return (passed, total), deg, witnesses

def splice(rows):
    m = len(rows) - 1
    I = [u for u in range(1, m + 1) if rows[u] & 1]
    O = list(bits(rows[0]))
    assert len(I) == len(O) == 3
    d = [(rows[u] >> 1) << (side*m) for side in range(2) for u in range(1, m+1)]
    for side in range(2):
        for u, v in zip(I, O):
            d[side*m+u-1] |= 1 << ((1-side)*m+v-1)
    return d

def formula(n, r, c):
    # No upper bound on a high semidegree; no forest or fragment-disjointness clauses.
    p = r + c - n + 1
    a, b = c-p, r-p
    A = list(range(1, 1+a))
    B = list(range(1+a, 1+a+b))
    Z = list(range(1+a+b, n))
    assert len(Z) == p
    R, C = set(B+Z), set(A+Z)
    V = range(n)
    f, pool = [], IDPool()
    var = pool.id
    E = {(u,v):var() for u in V for v in V if u != v}
    def lower(L, k):
        f.extend(list(t) for t in combinations(L, len(L)-k+1))
    def upper(L, k):
        f.extend([-x for x in t] for t in combinations(L, k+1))
    for u in V:
        for L, high in (([E[u,v] for v in V if v != u], u in R),
                        ([E[v,u] for v in V if v != u], u in C)):
            lower(L, 4 if high else 3)
            if not high:
                upper(L, 3)

    # Lex-maximal adjacency vector under each transposition within a degree type.
    order = [(i,j) for v in range(1,n) for i,j in [(0,v),(v,0)]]
    order += [(u,v) for u,v in E if u and v]
    for G in (A, B, Z):
        for i,j in combinations(G,2):
            def perm(u):
                return j if u == i else i if u == j else u
            seen, gate = set(), []
            for u,v in order:
                x,y = E[u,v],E[perm(u),perm(v)]
                if x == y or x in seen:
                    continue
                seen.update((x,y))
                f.append(gate+[x,-y])
                z = var()
                f.extend([gate+[x,z],gate+[-y,z]])
                gate = [-z]

    for S in combinations(V,2):
        L = [i for i in V if i not in S]
        for k in range(2,len(L)-1):
            for X in combinations(L,k):
                f.append([E[u,v] for u in X for v in L if v not in X])

    strict = var()
    for u,v in E:
        if u not in R or v not in C:
            continue
        e = E[u,v]
        mid = [i for i in V if i not in (u,v)]
        x,y,s = {u:e},{v:e},{}
        for i in mid:
            x[i],y[i],s[i] = var(),var(),var()
            L = [x[i],y[i],s[i]]
            f.append([-e]+L)
            upper(L,1)
            f.extend([[-h,e] for h in L])
        upper(list(s.values()),2)
        f.append([-strict,-s[0]])
        f.append([-e]+[x[i] for i in mid])
        f.append([-e]+[y[i] for i in mid])
        for i in x:
            for j in y:
                if i != j and (i,j) != (u,v):
                    f.append([-x[i],-y[j],-E[i,j]])
        # Three length-two replacements alone would invalidate any witness.
        for T in combinations(mid,3):
            f.append([-e]+[-h for i in T for h in (E[u,i],E[i,v])])
    ov = []
    for i in range(1,n):
        z = var()
        ov.append(z)
        x,y = E[0,i],E[i,0]
        f.extend([[-z,x],[-z,y],[-x,-y,z]])
    selectors = []
    for j in range(4):
        g = var()
        selectors.append(g)
        for t in combinations(ov,j+1):
            f.append([-g]+[-h for h in t])
        for t in combinations(ov,len(ov)-j+1):
            f.append([-g]+list(t))
    return f,E,strict,selectors

def timed(solver, assumptions, seconds):
    timer = Timer(seconds, solver.interrupt)
    timer.start()
    try:
        return solver.solve_limited(assumptions=assumptions, expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        solver.clear_interrupt()

def run():
    deadline = monotonic()+265
    # Reversal allows r<=c. Four low tails and four low heads are necessary.
    cases = [(n,r,c) for n in (7,8,9) for r in range(n-3)
             for c in range(r,n-3) if r+c >= n-1]
    left = 4*len(cases)
    tally = {"UNSAT":0,"SAT":0,"budget":0}
    best = None
    for n,r,c in cases:
        f,E,strict,gs = formula(n,r,c)
        with Minisat22(bootstrap_with=f) as solver:
            for j,g in enumerate(gs):
                cap = max(.05, min(30., (deadline-monotonic())/left))
                left -= 1
                ans = timed(solver,[g,-strict],cap)
                status = {True:"SAT",False:"UNSAT",None:"budget"}[ans]
                tally[status] += 1
                print("order,high tails,high heads,overlap; unrestricted-witness result:",
                      n,r,c,j,status,flush=True)
                if ans is not True:
                    continue
                for enforce in (False,True):
                    if enforce:
                        ans = timed(solver,[g,strict],min(8.,max(.05,deadline-monotonic())))
                        print("strict result:",ans,flush=True)
                        if ans is not True:
                            break
                    model = set(solver.get_model())
                    rows = [sum(1<<v for v in range(n) if v != u and E[u,v] in model)
                            for u in range(n)]
                    sc,deg,w = audit(rows)
                    assert sc[0] == sc[1] and deg[0] == (3,3) and deg.count((3,3)) == 1
                    assert all(w.values())
                    heavy = [e for e in w if deg[e[0]][1]>3 and deg[e[1]][0]>3]
                    need = [e for e in heavy if all(s&1 for s,x in w[e])]
                    assert not enforce or not need
                    if best is None or len(need)<best:
                        best = len(need)
                        print("best gadget outmasks, strong checks, heavy count, root-required:",
                              rows,sc,len(heavy),need,flush=True)
                    d = splice(rows)
                    ss,dd,ww = audit(d)
                    redundant = [e for e in ww if not ww[e]]
                    print("splice checks, low-low count, redundant arcs:",ss,dd.count((3,3)),
                          redundant,flush=True)
                    if ss[0]==ss[1] and (3,3) not in dd and not redundant:
                        print("COUNTEREXAMPLE splice outmasks:",d,"degrees (in,out):",dd,
                              "heavy certificates (separator mask, reachable mask):",
                              {e:ww[e][0] for e in ww if dd[e[0]][1]>3 and dd[e[1]][0]>3},
                              flush=True)
                        return
    print("unrestricted totals:",tally,"best root-required count:",best)
run()
```
