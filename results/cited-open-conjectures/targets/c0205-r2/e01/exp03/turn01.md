```python
from itertools import combinations, permutations, product
from threading import Timer
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Glucose4

def wirings(b):
    Q = (0, 1, 2)
    group = [g for g in permutations(range(b)) if set(g[:3]) == set(Q)]
    seen = set()
    for P in permutations(range(b), 3):
        w = tuple(zip(Q, P))
        if w not in seen:
            yield w
            seen.update(tuple(sorted((g[i], g[j]) for i, j in w)) for g in group)

def profiles(b, w):
    # X = outdegree 3, Y = indegree 3, Z = neither; they must partition the block.
    # In the quotient heavy multigraph, a cycle lifts to a cycle, so h <= b+z-1.
    # Arcs per block = 3(x+y)+h-q >= 4b-min(x,y), hence q <= min(x,y)-2z-1.
    # If z=0 and x<=2, each X vertex has at most x successors in X,
    # including its possible interface successor. Thus q >= x(3-x).
    # Together these bounds force x,y>=3 (also when z>0).
    Q, P = map(set, zip(*w))
    W = set(w)
    sym = []
    for g in permutations(range(b)):
        image = {(g[i], g[j]) for i, j in w}
        if image == W:
            sym.append((g, False))
        if {(j, i) for i, j in image} == W:
            sym.append((g, True))
    seen, ans = set(), []
    for t in product(range(3), repeat=b):
        x, y, z = (t.count(i) for i in range(3))
        if min(x, y) < 3 or t in seen:
            continue
        for g, rev in sym:
            a = list(t)
            for i, c in enumerate(t):
                a[g[i]] = 1-c if rev and c < 2 else c
            seen.add(tuple(a))
        X = {i for i in range(b) if t[i] == 0}
        Y = {i for i in range(b) if t[i] == 1}
        cap = min(x,y)-2*z-1-sum(i in X and j in Y for i,j in w)
        if cap < max(0, sum(max(0, 3-(i in Q)-(x+z-1)) for i in X),
                        sum(max(0, 3-(j in P)-(y+z-1)) for j in Y)):
            continue
        # The local X set needs three external out-neighbors, and local Y
        # needs three external in-neighbors. cap bounds internal X->Y arcs.
        if min(z+cap+len(X & Q), z+cap+len(Y & P)) < 3:
            continue
        ans.append(t)
    return ans

def expanded(b, internal, w):
    return [(g*b+i,g*b+j,a) for g in range(3) for (i,j),a in internal.items()] + [
        (g*b+i,((g+1)%3)*b+j,None) for g in range(3) for i,j in w]

def masks(n):
    return [sum(1<<i for i in c) for k in range(3) for c in combinations(range(n),k)]

def adj(n, edges):
    f, r = [0]*n, [0]*n
    for i,j in edges:
        assert i != j and not f[i] & (1<<j)
        f[i] |= 1<<j
        r[j] |= 1<<i
    return f,r

def reach(f, alive, start):
    visited = todo = start
    while todo:
        v = todo & -todo
        new = f[v.bit_length()-1] & alive & ~visited
        visited |= new
        todo = (todo ^ v) | new
    return visited

def badcuts(n, edges, allowed):
    f,r = adj(n,edges)
    full = (1<<n)-1
    cuts = set()
    for s in masks(n):
        live = full ^ s
        for backward, a in enumerate((f,r)):
            u = reach(a,live,live & -live)
            if u == live:
                continue
            v = live ^ u
            if backward:
                u,v = v,u
            cut = {h for i,j,h in allowed if u>>i&1 and v>>j&1}
            assert None not in cut
            cuts.add(tuple(sorted(cut)))
    return sorted(cuts)

def certificate(b, edges):
    n = 3*b
    assert not badcuts(n,edges,[(i,j,None) for i,j in edges])
    f,r = adj(n,edges)
    full, ss = (1<<n)-1, masks(n)
    reps = []
    for i,j in edges:
        f[i] ^= 1<<j
        for s in ss:
            if (s>>i | s>>j)&1:
                continue
            u = reach(f,full^s,1<<i)
            if not u>>j&1:
                v = full ^ (s|u)
                assert [(a,d) for a,d in edges if u>>a&1 and v>>d&1] == [(i,j)]
                if i < b:
                    reps.append((i,j,s,u))
                break
        else:
            raise AssertionError(("noncritical",i,j))
        f[i] |= 1<<j
    return [(r[i].bit_count(),f[i].bit_count()) for i in range(n)], sorted(reps)

def instance(b,w,types):
    pool, cnf = IDPool(), []
    var = pool.id
    def atmost(ls,k):
        if len(ls)>k:
            cnf.extend(CardEnc.atmost(ls,k,vpool=pool).clauses)
    def atleast(ls,k,gate=None):
        for c in combinations(ls,len(ls)-k+1):
            cnf.append(([] if gate is None else [-gate])+list(c))
    def conjunction(ls):
        a = var()
        cnf.extend([[-a,l] for l in ls])
        cnf.append([a]+[-l for l in ls])
        return a
    V = range(b)
    Q,P = map(set,zip(*w))
    A = {(i,j):var() for i in V for j in V if i!=j}
    ho,hi = [[var() for i in V] for _ in range(2)]
    for i in V:
        for ls,k,h in (([A[i,j] for j in V if i!=j],3-(i in Q),ho[i]),
                       ([A[j,i] for j in V if i!=j],3-(i in P),hi[i])):
            atleast(ls,k)
            atleast(ls,k+1,h)
            for c in combinations(ls,k+1):
                cnf.append([h]+[-a for a in c])
        cnf.append([ho[i],hi[i]])
    ts = []
    for t in types:
        a = var()
        ts.append(a)
        for i,c in enumerate(t):
            cnf += [[-a,ho[i] if c!=0 else -ho[i]],[-a,hi[i] if c!=1 else -hi[i]]]
    cnf.append(ts)
    he = {e:conjunction([a,ho[e[0]],hi[e[1]]]) for e,a in A.items()}
    ext = {e:conjunction([ho[e[0]],hi[e[1]]]) for e in w}
    q = [conjunction([a,-ho[i],-hi[j]]) for (i,j),a in A.items()]
    q += [conjunction([-ho[i],-hi[j]]) for i,j in w]
    atmost(q,max(min(t.count(0),t.count(1))-2*t.count(2)-1 for t in types))
    atmost(list(he.values())+list(ext.values()),b-1+max(t.count(2) for t in types))
    for e in ext.keys() & he.keys():
        cnf.append([-ext[e],-he[e]])
    H = he | ext
    for i,k in combinations(V,2):
        for j,l in combinations(V,2):
            rect = ((i,j),(i,l),(k,j),(k,l))
            if all(e in H for e in rect):
                cnf.append([-H[e] for e in rect])

    # All connectivity cuts whose tail side or head side is inside a block.
    for size in range(1,b+1):
        for sub in combinations(V,size):
            U = set(sub)
            B = set(V)-U
            for reverse,ports in ((False,Q),(True,P)):
                k = 3-len(U & ports)
                if k<=0:
                    continue
                for s in combinations(B,min(k-1,len(B))):
                    cnf.append([A[j,i] if reverse else A[i,j] for i in U for j in B-set(s)])

    all_arcs = expanded(b,A,w)
    n = 3*b
    for (i,j),a in A.items():
        # A light selected arc has the degree witness: delete the other two
        # successors of its tail or the other two predecessors of its head.
        # For a heavy selected arc explicitly encode a full three-block cut.
        h = he[i,j]
        U,S = [[var() for _ in range(n)] for _ in range(2)]
        cnf += [[-h,U[i]],[-U[j]],[-S[j]]]
        atmost(S,2)
        for u,s in zip(U,S):
            cnf.extend(([-u,-s],[-u,h],[-s,h]))
        for v,d,l in all_arcs:
            if (v,d)!=(i,j):
                cnf.append([-U[v],U[d],S[d]]+([] if l is None else [-l]))
        # Redundant direct obstructions: three disjoint local bypass paths.
        others = [v for v in V if v not in (i,j)]
        for size in range(3,len(others)+1):
            for seq in permutations(others,size):
                for c,d in combinations(range(1,size),2):
                    if not seq[0]<seq[c]<seq[d]:
                        continue
                    paths = [seq[:c],seq[c:d],seq[d:]]
                    cnf.append([-a]+[-A[v,z] for path in paths
                                      for v,z in zip((i,)+path,path+(j,))])
    return cnf,A,all_arcs

def search(b,w,deadline):
    types = profiles(b,w)
    if not types:
        return "EXCLUDED: 0 degree profiles"
    cnf,A,allowed = instance(b,w,types)
    rounds = cuts = 0
    with Glucose4(bootstrap_with=cnf) as solver:
        timer = Timer(max(0.001,deadline-monotonic()),solver.interrupt)
        timer.start()
        try:
            while monotonic()<deadline:
                sat = solver.solve_limited(expect_interrupt=True)
                if sat is None:
                    break
                if not sat:
                    return f"UNSAT profiles={len(types)} models={rounds} reachability_cuts={cuts}"
                model = set(solver.get_model())
                edges = [(i,j) for i,j,a in allowed if a is None or a in model]
                violations = badcuts(3*b,edges,allowed)
                rounds += 1
                if not violations:
                    deg,cert = certificate(b,edges)
                    assert (3,3) not in deg
                    print("FOUND b,w,internal:",b,w,[e for e,a in A.items() if a in model])
                    print("degrees (in,out):",deg,"all arcs checked:",len(edges))
                    print("(tail,head,S_bitmask,U_bitmask), other certificates by block rotation:",cert)
                    return "SAT"
                for c in violations:
                    solver.add_clause(list(c))
                cuts += len(violations)
        finally:
            timer.cancel()
            timer.join()
    return f"TIMEOUT profiles={len(types)} models={rounds} reachability_cuts={cuts}"

start = monotonic()
b = 6
control = {(i,j):1 for i in range(b) for j in range(b) if i!=j and i//3==j//3}
control.update({(i,3+i):1 for i in range(3)})
edges = [(i,j) for i,j,_ in expanded(b,control,[(3+i,i) for i in range(3)])]
deg,cert = certificate(b,edges)
assert deg == [(3,3)]*18
print("CONTROL: strong deletion sets",len(masks(18)),"critical arcs",len(edges),
      "(3,3) vertices",len(deg),flush=True)

jobs = [(b,w) for b in (5,6,7) for w in wirings(b)]
print("Wiring counts:",{b:sum(k==b for k,_ in jobs) for b in (5,6,7)},flush=True)
weights = {5:0.2,6:1,7:3}
for idx,(b,w) in enumerate(jobs):
    now = monotonic()
    share = weights[b]/sum(weights[k] for k,_ in jobs[idx:])
    result = search(b,w,now+max(0.01,(start+275-now)*share))
    print("b",b,"heads for exits 0,1,2:",tuple(j for i,j in w),result,flush=True)
    if result=="SAT":
        break
```
