```python
from itertools import combinations
from time import monotonic
from collections import Counter
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

X, Y, V = tuple(range(7)), tuple(range(7, 15)), tuple(range(15))
interface = {(0, 7), (0, 8), (1, 9), (2, 10)}
heavy = [(u, v) for u in Y for v in X]
deletions = [sum(1 << i for i in t) for k in range(3) for t in combinations(V, k)]
ALL = (1 << 15) - 1
assert len(deletions) == 121

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def reach(rows, root, allowed):
    seen = front = 1 << root
    while front:
        nxt = 0
        for i in bits(front):
            nxt |= rows[i]
        front = nxt & allowed & ~seen
        seen |= front
    return seen

def checked_unsat(clauses):
    with Glucose4(bootstrap_with=clauses, with_proof=True) as g:
        assert not g.solve()
        proof = g.get_proof() or []
    count = 0
    with Minisat22(bootstrap_with=clauses) as m:
        for line in proof:
            if line.startswith("d"):
                continue
            c = list(map(int, line.split()))
            assert c.pop() == 0
            ok, _ = m.propagate(assumptions=[-x for x in c])
            assert not ok, ("non-RUP addition", c)
            m.add_clause(c)
            count += 1
        assert not m.propagate()[0]
    return count

def run(a, seconds):
    ids, clauses = IDPool(), []
    g = Glucose4()
    def add(c):
        c = list(c)
        clauses.append(c)
        g.add_clause(c)
    def card(lits, n, how="equals", gate=None):
        for c in getattr(CardEnc, how)(lits=list(lits), bound=n, vpool=ids).clauses:
            add(c if gate is None else [-gate] + c)
    def disj(lits):
        z = ids.id()
        add([-z] + list(lits))
        for t in lits:
            add([-t, z])
        return z

    A = {(i,j): ids.id() for i in V for j in V
         if i != j and (i not in X or j not in Y or (i,j) in interface)}
    for ij in sorted(interface):
        add([A[ij]])
    exc = [ids.id() for _ in X]
    card(exc, 1)
    for i in V:
        card([z for (u,v),z in A.items() if u == i], 3 if i in X else 4)
        col = [z for (u,v),z in A.items() if v == i]
        if i in X:
            card(col + [-exc[i]], 5)
        else:
            card(col, 3)

    # Every nonempty subset of X needs three outgoing boundary vertices;
    # every nonempty subset of Y needs three incoming boundary vertices.
    # Enumerate exactly the possible two-vertex covers of those boundaries.
    for P in (X, Y):
        for m in range(1, 1 << len(P)):
            U = {P[i] for i in bits(m)}
            outside = sorted(set(P) - U)
            fixed = ({v for u,v in interface if u in U} if P == X
                     else {u for u,v in interface if v in U})
            if len(fixed) >= 3:
                continue
            for cut in combinations(outside, min(len(outside), 2-len(fixed))):
                W = set(outside) - set(cut)
                add([A[i,j] if P == X else A[j,i] for i in sorted(U) for j in sorted(W)])

    def partition(gate=None):
        L, S, R = [[ids.id() for _ in V] for _ in range(3)]
        for p in zip(L,S,R):
            add(list(p) if gate is None else [-gate, *p])
            for i,j in combinations(p, 2):
                add([-i,-j])
            if gate is not None:
                for i in p:
                    add([-i,gate])
        return L,S,R

    L,S,R = partition()
    card([S[i] for i in X], a)
    card([S[i] for i in Y], 2-a)
    add([L[i] for i in X])
    add([R[i] for i in Y])
    # Heads of the four arcs are distinct. Count x0 just once on the tail side.
    card([L[u] for u,v in sorted(interface)], 3-a, "atleast")
    card([disj([R[7],R[8]]), R[9], R[10]], 1+a, "atleast")
    planted = {e: ids.id() for e in heavy}
    card(planted.values(), 1)
    for (i,j),z in A.items():
        c = [-L[i],-R[j],-z]
        if (i,j) in planted:
            t = planted[i,j]
            c.append(t)
            for w in (L[i], R[j], z):
                add([-t,w])
        add(c)
    # Free vertices can be ordered L, S, R in the planted partition.
    for group in (X[3:], Y[4:], Y[:2]):
        for i,j in zip(group,group[1:]):
            add([-L[j],L[i]])
            add([-R[i],R[j]])

    exact = {}
    def enable_witness(e):
        if e in exact:
            return
        u,v = e
        z = A[e]
        l,s,r = partition(z)
        card(s, 2, gate=z)
        add([-z,l[u]])
        add([-z,r[v]])
        for (i,j),b in A.items():
            if (i,j) != e:
                add([-l[i],-r[j],-b])
        for (p,q),(ll,rr) in exact.items():
            if q == v:
                for i in V:
                    add([-l[i],-ll[i]])
            if p == u:
                for i in V:
                    add([-r[i],-rr[i]])
        exact[e] = l,r

    start = monotonic()
    stats = Counter()
    best = -1
    bestdata = None
    status = "budget exhausted"
    g.conf_budget(1800)
    while monotonic()-start < seconds:
        ans = g.solve_limited()
        if ans is None:
            g.conf_budget(1800)
            continue
        if not ans:
            status = "UNSAT"
            break
        pos = set(x for x in g.get_model() if x > 0)
        E = [(i,j) for (i,j),z in A.items() if z in pos]
        rows,cols = [0]*15,[0]*15
        for i,j in E:
            rows[i] |= 1 << j
            cols[j] |= 1 << i
        assert len(set(E) & set(heavy)) == 12
        stats["adjacencies"] += 1
        failed = set()
        for d in deletions:
            keep = ALL ^ d
            root = (keep & -keep).bit_length()-1
            for rev,mat in enumerate((rows,cols)):
                U = reach(mat,root,keep)
                if U != keep:
                    W = keep ^ U
                    failed.add((W,U) if rev else (U,W))
        if failed:
            for U,W in sorted(failed):
                add([A[i,j] for i in bits(U) for j in bits(W) if (i,j) in A])
            stats["connectivity_clauses"] += len(failed)
            continue
        stats["strong"] += 1
        sep, removable = {}, []
        for u,v in E:
            if (u,v) not in planted:
                continue
            rows[u] ^= 1 << v
            for d in deletions:
                if d & ((1 << u) | (1 << v)):
                    continue
                if not (reach(rows,u,ALL ^ d) >> v & 1):
                    sep[u,v] = list(bits(d))
                    break
            else:
                removable.append((u,v))
            rows[u] ^= 1 << v
        if len(sep) > best:
            best = len(sep)
            plant = next(e for e,t in planted.items() if t in pos)
            bestdata = (rows[:], sep, plant,
                        [[i for i in V if side[i] in pos] for side in (L,S,R)])
        if not removable:
            status = "CERTIFIED HIT"
            break
        D = nx.DiGraph()
        D.add_edges_from(E)
        for u,v in removable:
            assert (u,v) not in exact
            D.remove_edge(u,v)
            paths = list(nx.node_disjoint_paths(D,u,v,cutoff=3))
            interiors = [i for p in paths for i in p[1:-1]]
            assert len(paths) == 3 and len(set(interiors)) == len(interiors)
            edges = {(u,v)} | {ij for p in paths for ij in zip(p,p[1:])}
            assert edges <= set(E)
            add([-A[ij] for ij in sorted(edges)])
            stats["bypass_clauses"] += 1
            enable_witness((u,v))
            D.add_edge(u,v)
        g.conf_budget(1800)
    g.delete()
    print("a",a,status,dict(stats),"best critical / 12:",best,
          "activated witness encodings:",len(exact), flush=True)
    if status == "UNSAT" and not exact:
        print("independently checked RUP additions:",checked_unsat(clauses),flush=True)
    if bestdata is not None:
        print("best rows, separators, planted arc, [L,S,R]:",bestdata,flush=True)

for a,seconds in [(2,12),(0,20),(1,180)]:
    run(a,seconds)
```
