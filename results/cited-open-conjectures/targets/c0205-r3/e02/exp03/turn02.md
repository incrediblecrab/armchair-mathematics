```python
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Turn-1 matching survivors, in decreasing number of component cuts.
bases = r"""
KHaKAD@CH_`o KQUc?C`CIO_w KJaGAC`CkO?p KJAKQ_`_GO_p
KHAMECoCGO`` KGEKAD`c?oco KHOKECocGW?p KIeKB?`CGC_p
K`OkECoCGO_p KXEKA@@CWS?p KMAKR?`CGO_p K@EMAD`K?Oo`
KJaKACbC?O_b K@EMAC`KIOO` KJ_KAC`CGWoo KHEKAD@CHOoo
KHEKAD@KKO?p KHQKECoCGO_p KICKBE_cGW?p KJaKAC`CGO_p
KMCKAC`gGW?p KIEKAC`KKO?p KLCKAC`oGW?p KXCKAD@cGW?p
KHEKAC`SKO?p KHELAD@CGOo` KHMMAC@CG@o` KJEM?C`?WOo`
KQUcAC`CGO_p KXCKAD@CGWoo KXEKAD?CGP_w KHMKAD@CK?_p
KHeKAD@CH?_p KIeKACBCH?c` KXC[AD@_GO_p KYUC?K`CGO_p
K\OGACBCGWoo KMYC?K`CGO_p
""".split()
assert len(set(bases)) == len(bases) == 38
N = 18
ALL = (1 << N) - 1
deletions = [sum(1 << x for x in s) for k in range(4)
             for s in combinations(range(N), k)]
assert len(deletions) == 988

def cuts_for(E):
    # A base-free cut of L(G)-S partitions the surviving edges into
    # two collections using disjoint vertices of G. Assign the unused
    # vertices of G arbitrarily. All d boundary edges then belong to S.
    cuts = []
    for A in range(1, (1 << 12)-1, 2):
        L = R = 0
        for i, (x, y) in enumerate(E):
            a, b = A >> x & 1, A >> y & 1
            if a == b:
                if a:
                    L |= 1 << i
                else:
                    R |= 1 << i
        boundary = ALL ^ (L | R)
        d = boundary.bit_count()
        if d <= 3 and L and R:
            assert 1 <= d and min(L.bit_count(), R.bit_count()) > 3-d
            cuts.append((L, R, boundary, 4-d))
            cuts.append((R, L, boundary, 4-d))
    return cuts

def reach(adj, root, alive):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        todo ^= b
        new = adj[b.bit_length()-1] & alive & ~seen
        todo |= new
        seen |= new
    return seen

def verify_added(E, arcs, cuts):
    assert len(arcs) == 9 and len({x for p in arcs for x in p}) == 18
    base = [sum(1 << j for j, f in enumerate(E)
                if i != j and not set(e).isdisjoint(f)) for i, e in enumerate(E)]
    out, inc = base.copy(), base.copy()
    for i, j in arcs:
        assert not out[i] & (1 << j)
        out[i] |= 1 << j
        inc[j] |= 1 << i
    for S in deletions:
        alive = ALL ^ S
        root = (alive & -alive).bit_length()-1
        assert reach(out, root, alive) == reach(inc, root, alive) == alive
    cert = {}
    for L, R, boundary, t in cuts:
        cross = [(u,v) for u,v in arcs if L >> u & 1 and R >> v & 1]
        assert len(cross) >= t
        if len(cross) == t:
            for u,v in cross:
                S = boundary | sum(1 << x for x,y in cross if x != u)
                assert S.bit_count() == 3 and not (S & ((1 << u) | (1 << v)))
                out[u] ^= 1 << v
                U = reach(out, u, ALL ^ S)
                out[u] ^= 1 << v
                assert not (U >> v & 1)
                cert.setdefault((u,v), (S,U))
    assert set(cert) == set(arcs)
    return [cert[e] for e in arcs]

def solve_base(code):
    G = nx.from_graph6_bytes(code.encode())
    E = sorted(tuple(sorted(e)) for e in G.edges())
    cuts = cuts_for(E)
    # m arcs crossing an ordered cut are vertex-disjoint. After deleting
    # the d boundary vertices one can kill at most 3-d of these arcs,
    # and any chosen 3-d can be killed. Thus m >= 4-d is necessary and
    # sufficient; an arc is critical iff it crosses some cut at equality.
    groups = defaultdict(list)
    for i in range(N):
        groups[tuple(1 if L >> i & 1 else -1 if R >> i & 1 else 0
                     for L,R,_,_ in cuts)].append(i)
    sig = sorted(groups)
    verts = [groups[s] for s in sig]
    pool = IDPool()
    clauses = []
    incident = [[] for _ in sig]
    crossing = [[] for _ in cuts]
    tight = [pool.id() for _ in cuts]
    types = {}

    def card(lits, lo=None, hi=None, gate=None):
        def add(cl):
            clauses.append(([-gate] if gate is not None else []) + list(cl))
        if (lo is not None and lo > len(lits)) or (hi is not None and hi < 0):
            add([])
            return
        if lo is not None and lo > 0:
            for cl in CardEnc.atleast(lits, lo, vpool=pool,
                                      encoding=EncType.seqcounter).clauses:
                add(cl)
        if hi is not None and hi < len(lits):
            for cl in CardEnc.atmost(lits, hi, vpool=pool,
                                     encoding=EncType.seqcounter).clauses:
                add(cl)

    # In this stage identically situated edge-vertices are interchangeable:
    # arcs between separated types are always nonadjacent base pairs.
    for a, sa in enumerate(sig):
        for b, sb in enumerate(sig):
            J = [j for j in range(len(cuts)) if sa[j] == 1 and sb[j] == -1]
            if not J:
                continue
            cap = min(len(verts[a]), len(verts[b]), max(cuts[j][3] for j in J))
            xs = [pool.id() for _ in range(cap)]  # unary multiplicity
            types[a,b] = xs
            clauses.extend([[-y,x] for x,y in zip(xs,xs[1:])])
            clauses.append([-xs[0]] + [tight[j] for j in J])
            incident[a].extend(xs)
            incident[b].extend(xs)
            for j in J:
                crossing[j].extend(xs)
    for vs, lits in zip(verts, incident):
        card(lits, len(vs), len(vs))
    for j, (_,_,_,t) in enumerate(cuts):
        card(crossing[j], lo=t)
        card(crossing[j], hi=t, gate=tight[j])

    with Solver(name='g4', bootstrap_with=clauses) as solver:
        sat = solver.solve()
        model = set(solver.get_model()) if sat else set()
    profile = tuple(sum(1 for c in cuts if c[2].bit_count() == d)//2
                    for d in (1,2,3))
    if not sat:
        return profile, None, None
    arcs = []
    for (a,b), xs in types.items():
        for x in xs:
            if x in model:
                arcs.append((verts[a].pop(), verts[b].pop()))
    arcs.sort()
    return profile, arcs, verify_added(E, arcs, cuts)

counts = Counter()
for code in bases:
    prof, arcs, cert = solve_base(code)
    counts[arcs is not None] += 1
    print(code, "G cut counts d=1,2,3:", prof,
          "UNSAT" if arcs is None else "SAT", flush=True)
    if arcs is not None:
        print("  oriented edge indices (lexicographically sorted G edges):", arcs,
              "verified 988 deletions; added witnesses (S,U) as bit masks:", cert,
              flush=True)
print("Added-critical stage:", dict(counts), "on 38 survivors; 47 already excluded")
```
