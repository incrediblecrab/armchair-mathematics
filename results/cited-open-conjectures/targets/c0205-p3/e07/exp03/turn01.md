```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

N = 17
V = range(N)
ALL = (1 << N) - 1
T = [(0, 1, 2), (1, 3, 4), (0, 2, 4)]
DELS = [sum(1 << v for v in S) for k in range(3) for S in combinations(V, k)]
assert len(DELS) == 154

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def reach(rows, root, allowed):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & allowed & ~seen
        todo |= new
        seen |= new
    return seen

# Enumerate the fourteen arcs touching the two private vertices of one leaf.
LE = [(u, v) for u in range(5) for v in range(5) if u != v and max(u, v) >= 3]
LP = []
for m in range(1 << len(LE)):
    E = {e for i, e in enumerate(LE) if m >> i & 1}
    if any(sum(w in e for e in E) < 7 for w in (3, 4)):
        continue
    if any(not any((u, v) in E for v in Q) or not any((v, u) in E for v in Q)
           for t in range(3) for Q in [(t, 3, 4)] for u in Q):
        continue
    if any((u, v) in E and all((u, t) in E and (t, v) in E for t in range(3))
           for u, v in [(3, 4), (4, 3)]):
        continue
    LP.append(E)
print("necessary leaf patterns:", len(LP), flush=True)

nums = np.arange(1 << N, dtype=np.int32)
pc = np.array([i.bit_count() for i in range(1 << N)], dtype=np.uint8)
leaf_min = np.zeros((32, 32), dtype=np.uint8)
for l in range(32):
    for r in range(32):
        if not (l & r):
            leaf_min[l, r] = min(sum((l >> u & 1) and (r >> v & 1) for u,v in p)
                                 for p in LP)

def run(j, deadline):
    cliques = [tuple(range(5))]
    bags = []
    for i, t in enumerate(T):
        a = 5 + 4*i
        bag = (a, a+1, t[j], a+2, a+3)
        bags.append(bag)
        cliques += [(*t, a, a+1), bag]
    arcs = sorted({(x,y) for B in cliques for x in B for y in B if x != y})
    idx = {e:i for i,e in enumerate(arcs)}
    assert len(arcs) == 104
    out = [sum(1 << i for i,(x,y) in enumerate(arcs) if x == v) for v in V]
    inc = [sum(1 << i for i,(x,y) in enumerate(arcs) if y == v) for v in V]
    nbr = [sum(1 << y for x,y in arcs if x == v) for v in V]
    ids = IDPool(start_from=105)
    hist = Counter()
    best = None
    with Solver(name="g4") as sat:
        add = sat.add_clause
        for v in V:
            z = ids.id()
            for group, extra in [(out[v], -z), (inc[v], z)]:
                lits = [i+1 for i in bits(group)] + [extra]
                for C in CardEnc.atleast(lits, 4, vpool=ids, encoding=EncType.seqcounter).clauses:
                    add(C)
        leaf_data = []
        for B in bags:
            universe = sum(1 << idx[B[x],B[y]] for x,y in LE)
            patterns = [sum(1 << idx[B[x],B[y]] for x,y in P) for P in LP]
            switches = [ids.id() for _ in patterns]
            add(switches)
            for s,p in zip(switches,patterns):
                for h in bits(universe):
                    add([-s, h+1 if p >> h & 1 else -(h+1)])
            leaf_data.append((universe,patterns))

        def inspect(model):
            nonlocal best
            pos = {l for l in model if 1 <= l <= 104}
            E = [e for i,e in enumerate(arcs,1) if i in pos]
            rows, cols = [0]*N, [0]*N
            for x,y in E:
                rows[x] |= 1 << y
                cols[y] |= 1 << x
            deg = [(cols[v].bit_count(),rows[v].bit_count()) for v in V]
            assert all(min(p) >= 3 and p != (3,3) for p in deg)
            bad = set()
            for S in DELS:
                keep = ALL ^ S
                root = (keep & -keep).bit_length()-1
                for adj,rev in [(rows,False),(cols,True)]:
                    a = reach(adj,root,keep)
                    if a == keep:
                        continue
                    l,r = (keep^a,a) if rev else (a,keep^a)
                    C = tuple(i+1 for i,(x,y) in enumerate(arcs) if l >> x & 1 and r >> y & 1)
                    assert C and not pos.intersection(C)
                    bad.add(C)
            if bad:
                for C in sorted(bad):
                    add(list(C))
                return "cut"
            G = nx.DiGraph()
            G.add_nodes_from(V)
            G.add_edges_from(E)
            blocks, removable = {}, []
            for x,y in E:
                rows[x] ^= 1 << y
                endpoints = (1 << x) | (1 << y)
                if deg[x][1] == 3:
                    candidates = [rows[x]]
                elif deg[y][0] == 3:
                    candidates = [cols[y] ^ (1 << x)]
                else:
                    candidates = DELS
                for S in candidates:
                    if S & endpoints:
                        continue
                    if not (reach(rows,x,ALL^S) >> y & 1):
                        assert S.bit_count() <= 2
                        blocks[x,y] = list(bits(S))
                        break
                rows[x] |= 1 << y
                if (x,y) in blocks:
                    continue
                G.remove_edge(x,y)
                paths = list(nx.node_disjoint_paths(G,x,y,cutoff=3))
                assert len(paths) == 3
                interiors = [v for p in paths for v in p[1:-1]]
                assert len(interiors) == len(set(interiors))
                used = {(x,y)} | {e for p in paths for e in zip(p,p[1:])}
                add([-(idx[e]+1) for e in sorted(used)])
                G.add_edge(x,y)
                removable.append((x,y))
            hist[len(removable)] += 1
            if best is None or len(removable) < best[0]:
                best = (len(removable),rows[:],removable)
                print("j",j+1,"intact=154 arcs",len(E),"new best removable",len(removable),flush=True)
            if not removable:
                assert len(blocks) == len(E)
                print("HIT j",j+1,"rows",rows,"degrees(in,out)",deg,
                      "blockers",sorted(blocks.items()),flush=True)
                return "hit"
            return "bypass"

        sat.set_phases(list(range(1,105)))
        for _ in range(20):
            if not sat.solve():
                print("j",j+1,"UNSAT by refinement; intact histogram",dict(hist),flush=True)
                return
            if inspect(sat.get_model()) == "hit":
                return
            if sum(hist.values()) >= 4:
                break

        # Compile the remaining refinement problem exactly. A cut can fail
        # intactness or witness criticality only if it can have <=1 crossing.
        # It suffices to use exactly two deleted vertices: a smaller blocker
        # can be padded while preserving both endpoints of a missing path.
        projections = [sum(((nums >> v) & 1) << i for i,v in enumerate(B)) for B in bags]
        cuts = set()
        for S in DELS:
            if S.bit_count() != 2:
                continue
            L = nums[(nums & S) == 0][1:-1]
            R = (ALL ^ S) ^ L
            lb = sum(leaf_min[P[L],P[R]] for P in projections)
            L,R = L[lb <= 1],R[lb <= 1]
            ok = np.ones(len(L),dtype=bool)
            needL = np.zeros(len(L),dtype=np.uint8)
            needR = np.zeros(len(L),dtype=np.uint8)
            for v in V:
                if S >> v & 1:
                    continue
                # A vertex on the left needs three out-neighbours, one on
                # the right three in-neighbours. At most one on either side
                # can need the crossing arc, and none can need two.
                left = (L & (1 << v)) != 0
                cap = pc[np.where(left,L|S,R|S) & nbr[v]]
                ok &= cap >= 2
                needL += left & (cap == 2)
                needR += ~left & (cap == 2)
            ok &= (needL <= 1) & (needR <= 1)
            L,R = L[ok],R[ok]
            lo = np.zeros(len(L),dtype=np.uint64)
            hi = lo.copy()
            for i,(x,y) in enumerate(arcs):
                crosses = (((L >> x) & (R >> y)) & 1).astype(np.uint64)
                if i < 64:
                    lo |= crosses << i
                else:
                    hi |= crosses << (i-64)
            cuts.update(int(a) | (int(b)<<64) for a,b in zip(lo,hi))
        assert cuts and 0 not in cuts
        masks = sorted(cuts)
        del cuts
        # Remove strict supersets. If a larger cut is hit only by e,
        # every contained cut must also be hit only by e in an intact graph.
        octets = np.frombuffer(b"".join(m.to_bytes(13,"little") for m in masks),
                               dtype=np.uint8).reshape(-1,13).T.copy()
        tables = [[int.from_bytes(np.packbits((col & (255^b)) == 0,bitorder="little"),"little")
                   for b in range(256)] for col in octets]
        prime = []
        for m in masks:
            bs = m.to_bytes(13,"little")
            matches = tables[0][bs[0]]
            for a in range(1,13):
                if matches.bit_count() == 1:
                    break
                matches &= tables[a][bs[a]]
            if matches.bit_count() == 1:
                prime.append(m)
        print("j",j+1,"distinct screened cuts",len(masks),"inclusion-minimal",len(prime),flush=True)
        del tables, octets

        @lru_cache(None)
        def or_gate(m):
            lo = (m & -m).bit_length()-1
            hi = m.bit_length()-1
            if lo == hi:
                return hi+1
            shift = (hi ^ lo).bit_length()-1
            split = (hi >> shift) << shift
            a = m & ((1 << split)-1)
            l,r = or_gate(a),or_gate(m^a)
            g = ids.id()
            add([-l,g]); add([-r,g]); add([l,r,-g])
            return g

        witnesses = [[] for _ in arcs]
        forced = set()
        for m in prime:
            add([h+1 for h in bits(m)])
            possible = m
            for v in V:
                o,i = (out[v] & ~m).bit_count(),(inc[v] & ~m).bit_count()
                if min(o,i) < 2 or o+i < 6:
                    possible = 0
                    break
                if o == 2:
                    possible &= out[v]
                if i == 2:
                    possible &= inc[v]
                if o+i == 6:
                    possible &= out[v] | inc[v]
            for universe,patterns in leaf_data:
                overlap = m & universe
                if overlap and possible:
                    choices = 0
                    for p in patterns:
                        c = p & overlap
                        if c == 0:
                            choices |= m & ~universe
                        elif c.bit_count() == 1:
                            choices |= c
                    possible &= choices
            for h in bits(possible):
                other = m ^ (1 << h)
                if other:
                    witnesses[h].append(-or_gate(other))
                else:
                    forced.add(h)
        for h,ws in enumerate(witnesses):
            if h not in forced:
                add([-(h+1),*ws])
        print("j",j+1,"eligible singleton witnesses",sum(map(len,witnesses))+len(forced),
              "SAT variables",ids.top,flush=True)
        while monotonic() < deadline:
            sat.conf_budget(3000)
            ans = sat.solve_limited()
            if ans is False:
                print("j",j+1,"UNSAT; intact histogram",dict(sorted(hist.items())),
                      "best (removable,rows,arcs)",best,flush=True)
                return
            if ans is True:
                assert inspect(sat.get_model()) == "hit", "cut compilation disagrees with direct verification"
                return
        print("j",j+1,"TIMEOUT; intact histogram",dict(sorted(hist.items())),"best",best,flush=True)

start = monotonic()
for j in range(3):
    run(j,start+92*(j+1))
```
