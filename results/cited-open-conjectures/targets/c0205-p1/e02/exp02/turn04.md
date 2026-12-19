```python
from itertools import combinations
from time import monotonic
from pysat.formula import IDPool
from pysat.solvers import Minisat22

def path(rows, u, v, S, skip=None):
    parent = {u: -1}
    queue = [u]
    for i in queue:
        for j in range(len(rows)):
            if not (rows[i] >> j & 1) or j in S or j in parent or (i,j) == skip:
                continue
            parent[j] = i
            if j == v:
                p = [v]
                while p[-1] != u:
                    p.append(parent[p[-1]])
                return p[::-1]
            queue.append(j)
    return None

def reachable(rows, u, S, skip=None):
    seen = {u}
    queue = [u]
    for i in queue:
        for j in range(len(rows)):
            if rows[i] >> j & 1 and j not in S and j not in seen and (i,j) != skip:
                seen.add(j)
                queue.append(j)
    return seen

def audit(rows):
    n = len(rows)
    V = set(range(n))
    mask = lambda X: sum(1 << i for i in X)
    deg = [(sum(row >> i & 1 for row in rows), rows[i].bit_count()) for i in range(n)]
    W = {(u,v): [] for u in V for v in V if rows[u] >> v & 1}
    passed = total = 0
    for k in range(3):
        for st in combinations(range(n),k):
            S = set(st)
            L = V-S
            total += 1
            passed += all(reachable(rows,u,S) == L for u in L)
            for u,v in W:
                if u in S or v in S:
                    continue
                X = reachable(rows,u,S,(u,v))
                if v not in X:
                    W[u,v].append((mask(S),mask(X)))
    return (passed,total),deg,W

def splice(rows):
    m = len(rows)-1
    I = [i for i in range(1,m+1) if rows[i] & 1]
    O = [i for i in range(1,m+1) if rows[0] >> i & 1]
    assert len(I) == len(O) == 3
    d = [(rows[i] >> 1) << (s*m) for s in range(2) for i in range(1,m+1)]
    for s in range(2):
        for i,j in zip(I,O):
            d[s*m+i-1] |= 1 << ((1-s)*m+j-1)
    return d

def search(n, ell, r, c, seconds):
    # ell vertices (including root 0) have both semidegrees three.
    # An active heavy arc must have a two-vertex hitting set for all detours.
    p = ell+r+c-n
    a,b = c-p,r-p
    A = list(range(ell,ell+a))
    B = list(range(ell+a,ell+a+b))
    Z = list(range(ell+a+b,n))
    R,C = set(B+Z),set(A+Z)
    assert len(Z) == p
    V = list(range(n))
    U = set(V)
    pool = IDPool()
    E = {(u,v): pool.id() for u in V for v in V if u != v}
    F = []
    for u in V:
        for L,high in (([E[u,v] for v in V if v!=u],u in R),
                       ([E[v,u] for v in V if v!=u],u in C)):
            lb = 4 if high else 3
            F.extend(list(t) for t in combinations(L,len(L)-lb+1))
            if not high:
                F.extend([-x for x in t] for t in combinations(L,4))

    # Order only by the two root-incidence bits. No graph lex-leader or
    # fragment/forest constraints; all four root overlaps searched jointly.
    for G in (list(range(1,ell)),A,B,Z):
        for i,j in zip(G,G[1:]):
            a1,b1,a2,b2 = E[0,i],E[i,0],E[0,j],E[j,0]
            F.extend([[a1,-a2],[a1,a2,b1,-b2],[-a1,-a2,b1,-b2]])

    hit = {}
    for u in sorted(R):
        for v in sorted(C-{u}):
            e = E[u,v]
            M = [i for i in V if i not in (u,v)]
            z = {i:pool.id() for i in M}
            hit[u,v] = z
            F.extend([-x,-y,-w] for x,y,w in combinations(z.values(),3))
            for i in M:
                F.append([-e,-E[u,i],-E[i,v],z[i]])
                for j in M:
                    if i != j:
                        F.append([-e,-E[u,i],-E[i,j],-E[j,v],z[i],z[j]])

    end = monotonic()+seconds
    refinements = 0
    with Minisat22(bootstrap_with=F) as s:
        while monotonic()<end:
            s.conf_budget(1800)
            ans = s.solve_limited()
            if ans is None:
                continue
            if not ans:
                return "UNSAT",None,refinements
            model = set(s.get_model())
            rows = [sum(1<<v for v in V if v!=u and E[u,v] in model) for u in V]
            cuts = set()
            for st in combinations(V,2):
                S = set(st)
                L = U-S
                for u in L:
                    X = reachable(rows,u,S)
                    if X != L:
                        cuts.add(tuple(sorted(E[i,j] for i in X for j in L-X)))
            for (u,v),z in hit.items():
                if E[u,v] not in model:
                    continue
                S = {i for i in z if z[i] in model}
                assert len(S)<=2
                P = path(rows,u,v,S,(u,v))
                if P:
                    assert len(P)>=5
                    cuts.add(tuple([-E[u,v]]+[-E[i,j] for i,j in zip(P,P[1:])]
                                   +[z[i] for i in P[1:-1]]))
            if not cuts:
                sc,deg,W = audit(rows)
                assert sc[0]==sc[1] and all(W.values()) and deg.count((3,3))==ell
                return "SAT",rows,refinements
            for clause in cuts:
                s.add_clause(clause)
            refinements += len(cuts)
    return "budget",None,refinements

def run():
    # Guaranteed satisfiable control: the type counts of bidirected K_{3,4}.
    status,rows,_ = search(7,4,3,3,4)
    print("positive control:",status,flush=True)
    if rows is not None:
        sc,deg,W = audit(rows)
        print("control outmasks, strong checks, critical arcs, low-low count:",
              rows,sc,len(W),deg.count((3,3)),flush=True)

    deadline = monotonic()+210
    for n in (7,8,9):
        for ell in (1,2,3,4):
            cases = [(r,c) for r in range(1,n-3) for c in range(r,n-3)
                     if 0<=ell+r+c-n<=min(r,c)]
            tally = {"UNSAT":0,"SAT":0,"budget":0}
            for r,c in cases:
                if monotonic()>=deadline:
                    print("global budget reached",flush=True)
                    return
                status,rows,cuts = search(n,ell,r,c,min(3.0,deadline-monotonic()))
                tally[status] += 1
                if rows is None:
                    if ell==1:
                        print("one-root detour encoding:",(n,r,c),status,
                              "refinement clauses:",cuts,flush=True)
                    continue
                sc,deg,W = audit(rows)
                heavy = [e for e in W if deg[e[0]][1]>3 and deg[e[1]][0]>3]
                need = [e for e in heavy if all(s&1 for s,x in W[e])]
                print("attained n,low-low,r,c; rows; connectivity; critical arcs; heavy; root-required:",
                      (n,ell,r,c),rows,sc,len(W),len(heavy),need,flush=True)
                d = splice(rows)
                sc2,deg2,W2 = audit(d)
                red = [e for e,w in W2.items() if not w]
                print("splice order, strong checks, low-low, redundant:",
                      len(d),sc2,deg2.count((3,3)),red,flush=True)
                if sc2[0]==sc2[1] and (3,3) not in deg2 and not red:
                    print("COUNTEREXAMPLE splice outmasks, degrees (in,out), heavy cut masks:",
                          d,deg2,{e:w[0] for e,w in W2.items()
                                  if deg2[e[0]][1]>3 and deg2[e[1]][0]>3},flush=True)
                    return
                break
            print("n,low-low,status counts:",n,ell,tally,flush=True)
            if tally["SAT"]:
                break
run()
```
