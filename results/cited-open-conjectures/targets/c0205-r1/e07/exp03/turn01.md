```python
from itertools import combinations
from hashlib import sha256
from pysat.solvers import Minisat22

V = tuple(range(21))
X, Y, G = V[:9], V[9:18], V[18:]
XV, YV, VV = set(X), set(Y), set(V)
deletions = [frozenset(s) for k in range(3) for s in combinations(V, k)]
assert len(deletions) == 232
internal = [(a, b) for block in (X, Y) for a in block for b in block if a != b]

def planted(pi):
    gx = [(18+i, 3*i+j) for i in range(3) for j in range(3)]
    yg = [(9+3*i+j, 18+i) for i in range(3) for j in range(3)]
    yx = [(9+3*i, 3*pi[i]) for i in range(3)]
    light = [(3*i+1, 18+(i+1)%3) for i in range(3)]
    light += [(18+i, 9+3*((i+1)%3)+1) for i in range(3)]
    return gx + yg + yx, set(gx + yg + yx + light)

def adjacency(A):
    out, inc = [set() for _ in V], [set() for _ in V]
    for a, b in A:
        out[a].add(b)
        inc[b].add(a)
    return out, inc

def reach(adj, root, s):
    seen, todo = {root}, [root]
    while todo:
        new = adj[todo.pop()] - seen - s
        seen.update(new)
        todo.extend(new)
    return seen

def connectivity(A):
    out, inc = adjacency(A)
    passed, failures = [0]*3, []
    for s in deletions:
        alive = VV - s
        root = min(alive)
        f, r = reach(out, root, s), reach(inc, root, s)
        if f == r == alive:
            passed[len(s)] += 1
        elif f != alive:
            failures.append((f, alive-f))
        else:
            failures.append((alive-r, r))
    return passed, failures

def heavy_cuts(A, H):
    cuts = {}
    for e in H:
        u, v = e
        out, _ = adjacency(A - {e})
        for s in deletions:
            if len(s) != 2 or u in s or v in s:
                continue
            l = reach(out, u, s)
            if v not in l:
                r = VV - s - l
                assert {(a,b) for a,b in A if a in l and b in r} == {e}
                cuts[e] = (sorted(l), sorted(s), sorted(r))
                break
    return cuts

def unit_conflict(clauses):
    true = set()
    while True:
        old = len(true)
        for c in clauses:
            if any(a in true for a in c):
                continue
            left = [a for a in c if -a not in true]
            if not left:
                return True
            if len(left) == 1:
                true.add(left[0])
        if len(true) == old:
            return False

def run(label, pi):
    H, P = planted(pi)
    out0, in0 = adjacency(P)
    wantout = [3]*9 + [4]*12
    wantin = [4]*9 + [3]*9 + [4]*3
    cin = [wantin[x] - len(in0[x]) for x in X]

    # Degree-correct control, independent of the witness search.
    B = {(a, (a+d)%9) for a in X for d in (1,2,3) if not (a%3 == 1 and d == 2)}
    control = P | B | {(9+b,9+a) for a,b in B}
    co, ci = adjacency(control)
    assert list(map(len,co)) == wantout and list(map(len,ci)) == wantin
    passed, bad = connectivity(control)
    cc = heavy_cuts(control, H)
    print(label, "control deletion passes", passed, "witnessed heavy arcs",
          [sum(e in cc for e in grp) for grp in (H[:9],H[9:18],H[18:])], flush=True)

    F, nv = [], 0
    def var():
        nonlocal nv
        nv += 1
        return nv
    def exact(lits, k):
        assert 0 <= k <= len(lits)
        F.extend([-a for a in t] for t in combinations(lits, k+1))
        F.extend(list(t) for t in combinations(lits, len(lits)-k+1))

    arc = {e:var() for e in internal}
    for v in V:
        exact([p for (a,b),p in arc.items() if a == v], wantout[v]-len(out0[v]))
        exact([p for (a,b),p in arc.items() if b == v], wantin[v]-len(in0[v]))

    parts = {}
    for e in H:
        l, s, r = ([var() for _ in V] for _ in range(3))
        parts[e] = l,s,r
        F.extend([[l[e[0]]], [r[e[1]]]])
        for i in V:
            exact([l[i],s[i],r[i]], 1)
        exact(s, 2)
        for a,b in sorted(P-{e}):
            F.append([-l[a],-r[b]])
        for (a,b),p in arc.items():
            F.append([-p,-l[a],-r[b]])

    # Necessary for strong connectivity: L meets X and R meets Y cannot
    # both hold. Their local boundary lower bounds sum to 6, whereas the
    # two separator vertices and three gateways can supply at most 5:
    # |S_X|+|S_Y| + |G_L|+|G_R|+2|G_S| = 5.
    for l,s,r in parts.values():
        F.extend([-l[x],-r[y]] for x in X for y in Y)

    # Common-tail head sides and common-head tail sides are disjoint
    # (fragment disjointness, Lemma 2.1).
    for e,h in combinations(H,2):
        for endpoint,side in ((0,2),(1,0)):
            if e[endpoint] == h[endpoint]:
                F.extend([-parts[e][side][v],-parts[h][side][v]] for v in V)

    projected = []
    for e in H[:9]:
        g, x = e
        l,s,r = parts[e]
        # If L meets X, R misses Y. Then R also misses every gateway:
        # each has three distinct planted Y predecessors, only two deletable.
        # Enumerate every remaining possibility Q=R contained in X.
        possible = []
        for mask in range(1,512):
            if not mask & (1<<x):
                continue
            Q = {v for v in X if mask & (1<<v)}
            forced = {a for a,b in P-{e} if a not in XV and b in Q}
            if g in forced or len(forced) > 2:
                continue
            # All other internal predecessors must fit in Q or in S_X.
            if all(cin[v] <= len(Q)-1 + 2-len(forced) for v in Q):
                possible.append(mask)
        projected.append(len(possible))
        if not possible:
            F.extend([-l[v]] for v in X)
        # Three internal predecessors cannot all belong to S.
        if cin[x] > 2:
            F.append([r[v] for v in X if v != x])

    up = unit_conflict(F)
    digest = sha256("".join(" ".join(map(str,c))+" 0\n" for c in F).encode()).hexdigest()
    print(label, "projected supports in gx order", projected,
          "vars", nv, "clauses", len(F), "unit conflict", up, "clause SHA256", digest, flush=True)

    with Minisat22(bootstrap_with=F) as solver:
        rejected = 0
        while solver.solve():
            m = set(solver.get_model())
            A = P | {e for e,p in arc.items() if p in m}
            passed, failures = connectivity(A)
            if not failures:
                cuts = heavy_cuts(A,H)
                assert len(cuts) == 21
                co,ci = adjacency(A)
                assert list(map(len,co)) == wantout and list(map(len,ci)) == wantin
                assert all(len(co[a]) == 3 or len(ci[b]) == 3 for a,b in A-set(H))
                matrices = [[sum(1<<(b-block[0]) for b in co[a] if b in block)
                             for a in block] for block in (X,Y)]
                print("HIT", label, pi, "internal row masks", matrices,
                      "deletion passes", passed, "cuts (L,S,R)", cuts, flush=True)
                return
            rejected += 1
            for l,r in failures:
                assert not any(a in l and b in r for a,b in P)
                solver.add_clause([p for (a,b),p in arc.items() if a in l and b in r])
        print(label, "UNSAT; disconnected SAT models rejected", rejected, flush=True)

for label,pi in [("id",(0,1,2)),("(01)",(1,0,2)),
                 ("(012)",(1,2,0)),("(021)",(2,0,1))]:
    run(label,pi)
```
