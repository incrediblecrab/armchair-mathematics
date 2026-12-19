```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

base = (356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560)
E = [(u,v) for u,m in enumerate(base) for v in range(14) if m>>v&1]
P,Q = set(range(7)),set(range(7,14))
H = [(12,6),(12,4),(10,4),(10,2),(8,2),(8,0),(7,0),
     (7,1),(9,1),(9,3),(11,3),(11,5),(13,5)]
L = [e for e in E if e[0] in P and e[1] in Q]
assert set(H)=={e for e in E if e[0] in Q and e[1] in P} and len(L)==6
FULL = (1<<28)-1

def reach(a,r,keep):
    got = todo = 1<<r
    while todo:
        b = todo & -todo
        new = a[b.bit_length()-1] & keep & ~got
        todo = (todo^b)|new
        got |= new
    return got

def check(a):
    N = len(a)
    rev = [sum((m>>v&1)<<u for u,m in enumerate(a)) for v in range(N)]
    count = 0
    for d in range(4):
        for S in combinations(range(N),d):
            keep = ((1<<N)-1)^sum(1<<v for v in S)
            r = (keep&-keep).bit_length()-1
            count += 1
            X = reach(a,r,keep)
            if X!=keep: return count,(X,S,keep^X)
            Y = reach(rev,r,keep)
            if Y!=keep: return count,(keep^Y,S,Y)
    return count,None

# The next tier uses four distinct base heavy/light pairs, switching
# both sheets of each pair (eight actual switches). All 63 signs are free.
# Only two base light arcs remain. If they share an endpoint, deleting
# that entire fiber destroys every P->Q path.
groups = [g for g in combinations(L,2) if g[0][0]!=g[1][0] and g[0][1]!=g[1][1]]
sidechecks = 0
side_ok = True
for side in (P,Q):
    for gone in (None,*sorted(side)):
        live = side-{gone}
        m = sum(1<<v for v in live)
        for v in live:
            sidechecks += 1
            side_ok &= reach(base,v,m)==m
assert max(sum(v in e for e in H) for v in range(14))<=2
print("retained light pairs",len(groups),"of",len(list(combinations(L,2))),
      "intra-side root/deletion checks",sidechecks,"all passed",side_ok,flush=True)

def layer(g, budget):
    pool = IDPool()
    var = pool.id
    f = Solver(name="cadical195")
    add = f.add_clause
    def one(opts):
        add(opts)
        for x,y in combinations(opts,2): add([-x,-y])
    def both(x,y):
        if not x or not y: return x or y
        z = var()
        add([-z,x]); add([-z,y]); add([z,-x,-y])
        return z

    sign = {e:var() for e in E}
    removed = [b for b in L if b not in g]
    keep = {a:var() for a in H}
    pair = {(a,b):var() for a in H for b in removed}
    for b in removed: one([pair[a,b] for a in H])
    for a in H: one([keep[a]]+[pair[a,b] for b in removed])

    # In a symmetric repair the retained heavy graph is a subforest
    # of the base path. Fiber relabeling can set all its signs to zero.
    # No sign of a switched slot is fixed by this convention.
    slots = []
    occupied = defaultdict(list)
    def slot(t,h,e,active,retained=False):
        if retained:
            add([-active,-sign[e]])
            alts = [(0,active)]
        else:
            alts = [(0,both(active,-sign[e])),(1,both(active,sign[e]))]
        for z,p in alts:
            if t==h and z==0: add([-p])
            for q in occupied[t,h,z]: add([-p,-q])
            occupied[t,h,z].append(p)
        slots.append((t,h,e,active,retained,alts))
    for e in E:
        if e not in H and e not in removed: slot(*e,e,0)
    for a in H:
        slot(*a,a,keep[a],True)
        for b in removed:
            slot(b[0],a[1],a,pair[a,b])
            slot(a[0],b[1],b,pair[a,b])

    ws = {}
    def witness(a):
        X,Y,S = ([var() for _ in range(28)] for _ in range(3))
        ws[a] = (X,Y,S)
        f.append_formula(CardEnc.atmost(S,3,vpool=pool,encoding=EncType.seqcounter).clauses)
        for x,y,z in zip(X,Y,S):
            add([x,y,z]); add([-x,-y]); add([-x,-z]); add([-y,-z])
        add([-keep[a],X[a[0]]]); add([-keep[a],Y[a[1]]])
        for b,(U,V,_) in ws.items():
            if b==a: continue
            if a[0]==b[0] or a[1]==b[1]:
                W,Z = (Y,V) if a[0]==b[0] else (X,U)
                for x,y in zip(W,Z): add([-keep[a],-keep[b],-x,-y])

        xx = [both(X[v],X[14+v]) for v in range(14)]
        yy = [both(Y[v],Y[14+v]) for v in range(14)]
        if side_ok:
            # Even without the tested base edge, both sides survive a
            # one-vertex deletion strongly; at least one of the two light
            # matching edges and one of the other eight heavy edges survive.
            # Thus B-a is strongly 2-connected. Two disjoint base paths
            # lift to four paths between full fibers, immune to three deletions.
            mode = var()
            for v in range(14):
                add([-xx[v],mode]); add([-yy[v],-mode])
        for t,h,e,on,ret,alts in slots:
            tested = ret and e==a
            if not tested:
                guard = [-on] if on else []
                for off in (0,14):
                    add(guard+[-xx[t],-Y[h+off]])
                    add(guard+[-X[t+off],-yy[h]])
            for z,p in alts:
                for s in (0,1):
                    if tested and not s: continue
                    add([-p,-X[t+14*s],-Y[h+14*(s^z)]])

    def solve(n):
        f.conf_budget(n)
        return f.solve_limited()
    ce = 0
    try:
        for i,a in enumerate(H,1):
            witness(a)
            if i not in (7,10,13): continue
            res = solve(1800 if i<13 else budget)
            if res is False: return "excluded",i,ce
        while res is True:
            m = set(f.get_model())
            switches = [(a,b) for (a,b),v in pair.items() if v in m]
            assert len(switches)==4
            bits = sum(1<<j for j,e in enumerate(E) if sign[e] in m)
            # Rebuild from the original lift and actual selected switches,
            # independently of the SAT adjacency alternatives.
            tail = {e:e[0] for e in E}
            for a,b in switches: tail[a],tail[b] = tail[b],tail[a]
            adj = [0]*28
            edges = set()
            for j,e in enumerate(E):
                for s in (0,1):
                    t,h = tail[e]+14*s,e[1]+14*(s^(bits>>j&1))
                    assert t!=h and (t,h) not in edges
                    adj[t] |= 1<<h
                    edges.add((t,h))
            assert edges=={(t+14*s,h+14*(s^z)) for t,h,e,on,r,alts in slots
                           for z,p in alts if p in m for s in (0,1)}
            cuts = []
            for a in H:
                if keep[a] not in m: continue
                W = [v for v,p in enumerate(ws[a][2]) if p in m]
                for s in (0,1):
                    t,h = a[0]+14*s,a[1]+14*s
                    S = sorted((v+14*s)%28 for v in W)
                    row = adj.copy()
                    row[t] ^= 1<<h
                    assert len(S)<=3 and t not in S and h not in S
                    assert not reach(row,t,FULL^sum(1<<v for v in S))>>h&1
                    cuts.append((t,h,S))
            n,fail = check(adj)
            if fail is None:
                deg = [(m.bit_count(),sum(q>>v&1 for q in adj)) for v,m in enumerate(adj)]
                assert n==3683 and all(min(d)>=4 and d!=(4,4) for d in deg)
                assert len(cuts)==18 and {(t,h) for t,h,_ in cuts}=={
                    (t,h) for t,h in edges if deg[t][0]>4 and deg[h][1]>4}
                print("CANDIDATE lex E bits",bits,"base pairs switched on BOTH sheets",switches,
                      "masks",adj,"heavy cuts",cuts,"connectivity passes",n,
                      "degree histogram",Counter(deg),flush=True)
                return "candidate",13,ce
            X,S,Y = fail
            crossing = {p for t,h,e,on,r,alts in slots for z,p in alts for s in (0,1)
                        if X>>(t+14*s)&1 and Y>>(h+14*(s^z))&1}
            assert not crossing&m
            add(list(crossing))
            ce += 1
            if monotonic()-start>235: return "unknown",13,ce
            res = solve(budget)
        return "unknown" if res is None else "excluded",13,ce
    finally:
        f.delete()

start = monotonic()
ans = {}
for g in groups:
    status,i,ce = layer(g,90000)
    ans[g] = status
    print("retained",g,status,"prefix",i,"connectivity clauses",ce,
          "elapsed",round(monotonic()-start,1),flush=True)
    if status=="candidate" or monotonic()-start>232: break
print("symmetric eight-switch tier:",dict(Counter(ans.values())),
      "unprocessed",[g for g in groups if g not in ans],
      "pairings per retained pair",13*12*11*10,flush=True)
```
