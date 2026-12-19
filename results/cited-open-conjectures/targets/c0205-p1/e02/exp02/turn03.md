```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.solvers import Glucose4

def build(n, overlap):
    # Independent cut-only encoding: no degree-type counts or structural theorems.
    V = range(n)
    O = set(range(1, 4))
    I = set(range(1, overlap+1)) | set(range(4, 7-overlap))
    assert len(I) == len(O) == 3 and len(I & O) == overlap
    pool = IDPool()
    E = {(u,v): pool.id() for u in range(1,n) for v in range(1,n) if u != v}
    fixed = {(0,v) for v in O} | {(u,0) for u in I}
    F = []
    unique = pool.id()
    lift = pool.id()
    for u in range(1,n):
        choose_out = pool.id()
        for L, fixed_degree, gate in (
            ([E[u,v] for v in range(1,n) if v != u], int(u in I), -choose_out),
            ([E[v,u] for v in range(1,n) if v != u], int(u in O), choose_out)
        ):
            for T in combinations(L, len(L)-(4-fixed_degree)+1):
                F.append([-unique, gate, *T])
    # Given the two root triples, permute only vertices of identical root signature.
    for i,j in combinations(range(1,n),2):
        if (i in I, i in O) != (j in I, j in O):
            continue
        def sw(u):
            return j if u == i else i if u == j else u
        gate, done = [], set()
        for (u,v),x in E.items():
            y = E[sw(u),sw(v)]
            if x == y or x in done:
                continue
            done.update((x,y))
            F.append(gate+[x,-y])
            z = pool.id()
            F.extend([gate+[x,z], gate+[-y,z]])
            gate = [-z]

    choices = {e:[] for e in E}
    for S in combinations(V,2):
        live = [i for i in V if i not in S]
        for k in range(1,len(live)):
            for xx in combinations(live,k):
                X = set(xx)
                Y = set(live)-X
                if any(u in X and v in Y for u,v in fixed):
                    continue  # strong-cut clause already true; no internal arc can be unique
                pairs = [(u,v) for u in xx if u for v in sorted(Y) if v]
                L = [E[e] for e in pairs]
                F.append(L)
                if not L:
                    continue
                g = pool.id()
                for e in pairs:
                    choices[e].append(g)
                # If selected, this cut has at most one arc. The preceding
                # positive clause ensures at least one, independent of selection.
                if len(L) <= 5:
                    F.extend([-g,-x,-y] for x,y in combinations(L,2))
                else:
                    prev = L[0]
                    for x in L[1:-1]:
                        z = pool.id()
                        F.extend([[-prev,z],[-x,z],[-g,-prev,-x]])
                        prev = z
                    F.append([-g,-prev,-L[-1]])
                # A non-singleton cut is only needed for a heavy arc. Singleton
                # cuts certify light arcs even if the root is in their separator.
                if 0 in S and min(len(X),len(Y)) > 1:
                    F.append([-lift,-g])
    for e,x in E.items():
        F.append([-x,*choices[e]])
    return F,E,fixed,unique,lift

def timed(s,assumptions,seconds):
    t = Timer(seconds,s.interrupt)
    t.start()
    try:
        return s.solve_limited(assumptions=assumptions,expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

def audit(rows):
    n = len(rows)
    V = range(n)
    full = (1<<n)-1
    cols = [sum(1<<u for u in V if rows[u]>>v&1) for v in V]
    deg = [(cols[v].bit_count(),rows[v].bit_count()) for v in V]
    def reach(adj,u,live,skip=-1):
        seen = todo = 1<<u
        while todo:
            b = todo & -todo
            todo ^= b
            a = b.bit_length()-1
            new = adj[a] & live & ~seen
            if a == u and skip >= 0:
                new &= ~(1<<skip)
            seen |= new
            todo |= new
        return seen
    W = {(u,v):[] for u in V for v in V if rows[u]>>v&1}
    good = total = 0
    for d in range(3):
        for S in combinations(V,d):
            s = sum(1<<u for u in S)
            live = full ^ s
            a = (live & -live).bit_length()-1
            total += 1
            good += (reach(rows,a,live) == live == reach(cols,a,live))
            for u,v in W:
                if u not in S and v not in S:
                    x = reach(rows,u,live,v)
                    if not x>>v&1:
                        W[u,v].append((s,x))
    return (good,total),deg,W

def splice(rows):
    m = len(rows)-1
    I = [u for u in range(1,m+1) if rows[u]&1]
    O = [v for v in range(1,m+1) if rows[0]>>v&1]
    d = [(rows[u]>>1)<<(s*m) for s in range(2) for u in range(1,m+1)]
    for s in range(2):
        for u,v in zip(I,O):
            d[s*m+u-1] |= 1<<((1-s)*m+v-1)
    return d

def run():
    deadline = monotonic()+265
    tasks = [(n,j) for n in (7,8,9) for j in range(4)]
    for index,(n,j) in enumerate(tasks):
        F,E,fixed,unique,lift = build(n,j)
        with Glucose4(bootstrap_with=F) as s:
            def rows():
                model = set(s.get_model())
                arcs = fixed | {e for e,x in E.items() if x in model}
                return [sum(1<<v for u,v in arcs if u == i) for i in range(n)]
            if index == 0:
                ctrl = timed(s,[-unique,-lift],4)
                print("positive control (multiple (3,3) allowed):",ctrl,flush=True)
                if ctrl:
                    d = rows()
                    sc,deg,W = audit(d)
                    assert sc[0] == sc[1] and all(W.values())
                    print("control outmasks, strong checks, critical arcs, (3,3) count:",
                          d,sc,len(W),deg.count((3,3)),flush=True)
            cap = max(.1,(deadline-monotonic())/(len(tasks)-index))
            ans = timed(s,[unique,-lift],cap)
            print("order, overlap, unrestricted one-root:",
                  n,j,{True:"SAT", False:"UNSAT", None:"budget"}[ans],flush=True)
            if ans is not True:
                continue
            for strict in (False,True):
                if strict and timed(s,[unique,lift],4) is not True:
                    break
                d = rows()
                sc,deg,W = audit(d)
                assert sc[0] == sc[1] and all(W.values()) and deg.count((3,3)) == 1
                need = [e for e,w in W.items() if deg[e[0]][1]>3 and deg[e[1]][0]>3
                        and all(smask&1 for smask,x in w)]
                print("gadget outmasks, root-required heavy:",d,need,flush=True)
                D = splice(d)
                sc,deg,W = audit(D)
                red = [e for e,w in W.items() if not w]
                print("splice strong checks, low-low count, redundant arcs:",
                      sc,deg.count((3,3)),red,flush=True)
                if sc[0] == sc[1] and (3,3) not in deg and not red:
                    print("COUNTEREXAMPLE splice outmasks, (in,out), heavy cut masks:",
                          D,deg,{e:w[0] for e,w in W.items()
                                 if deg[e[0]][1]>3 and deg[e[1]][0]>3},flush=True)
                    return
run()
```
