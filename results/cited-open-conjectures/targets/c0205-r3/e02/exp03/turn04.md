```python
from collections import Counter
from itertools import combinations
import gzip, json, tempfile
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Independent full-family check, without the heavy-arc forest bound,
# graph automorphisms, grouped edge types, or the turn-2 cut formula.
codes = r"""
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
assert len(set(codes)) == len(codes) == 38
N = 18
ALL = (1 << N) - 1
deletions = [sum(1 << v for v in s) for k in range(4)
             for s in combinations(range(N), k)]
assert len(deletions) == 988

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def flood(rows, root, alive, parents=None):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        todo ^= b
        v = b.bit_length()-1
        new = rows[v] & alive & ~seen
        if parents is not None:
            for w in bits(new):
                parents[w] = v
        seen |= new
        todo |= new
    return seen

def components(rows, alive):
    cs = []
    while alive:
        c = flood(rows, (alive & -alive).bit_length()-1, alive)
        cs.append(c)
        alive ^= c
    return cs

def unions(cs):
    masks = [0]
    for c in cs:
        masks += [m | c for m in masks]
    return masks

def minima(masks):
    out = []
    for m in sorted(set(masks), key=lambda x: (x.bit_count(), x)):
        if not any((p & m) == p for p in out):
            out.append(m)
    return out

def base(code):
    G = nx.from_graph6_bytes(code.encode())
    E = sorted(tuple(sorted(e)) for e in G.edges())
    adj = [sum(1 << j for j,f in enumerate(E) if j != i and not set(e).isdisjoint(f))
           for i,e in enumerate(E)]
    assert len(adj) == N and all(m.bit_count() == 4 for m in adj)
    return E, adj

def audit(code, matching):
    E, adj = base(code)
    out, inc = adj[:], adj[:]
    assert len(matching) == 9 and len({v for e in matching for v in e}) == 18
    for u,v in matching:
        assert not (adj[u] >> v & 1)
        out[u] |= 1 << v
        inc[v] |= 1 << u
    deg = Counter((a.bit_count(),b.bit_count()) for a,b in zip(out,inc))
    assert deg == {(4,5):9,(5,4):9}
    trees, critical, deletable = [], [], []
    for S in deletions:
        alive = ALL ^ S
        root = next(bits(alive))
        p,q = [-1]*N,[-1]*N
        assert flood(out,root,alive,p) == flood(inc,root,alive,q) == alive
        trees.append((S,root,p,q))
    for u in range(N):
        for v in list(bits(out[u])):
            out[u] ^= 1 << v
            for S in deletions:
                if S & ((1 << u) | (1 << v)):
                    continue
                U = flood(out,u,ALL ^ S)
                if not (U >> v & 1):
                    break
            else:
                deletable.append((u,v))
                out[u] |= 1 << v
                continue
            out[u] |= 1 << v
            W = ALL ^ (U | S)
            assert [(x,y) for x in bits(U) for y in bits(out[x] & W)] == [(u,v)]
            critical.append((u,v,S,U))
    assert len(critical)+len(deletable) == 81
    print("direct audit:", code, "988/988 strong; critical added/base:",
          sum((u,v) in matching for u,v,S,U in critical),
          sum((u,v) not in matching for u,v,S,U in critical),
          "deletable:", deletable, flush=True)
    if not deletable:
        data = dict(graph6=code,edges=E,matching=matching,trees=trees,critical=critical)
        with tempfile.NamedTemporaryFile(prefix="cubic12-k4-",suffix=".json.gz",
                                         delete=False) as f:
            f.write(gzip.compress(json.dumps(data).encode()))
            print("verified certificate:", f.name)
        print("COUNTEREXAMPLE:", E, matching, critical, flush=True)
    return not deletable

near = [(0,13),(4,2),(7,1),(9,5),(11,16),(12,8),(14,3),(15,6),(17,10)]
audit(codes[0],near)

def test(code):
    _, adj = base(code)
    shores = []
    marked = [0]*N
    for S in deletions:
        alive = ALL ^ S
        cs = components(adj,alive)
        if len(cs) == 1:
            continue
        for L in unions(cs):
            R = alive ^ L
            if L and R:
                shores.append((L,R))
                for u in bits(L):
                    marked[u] |= R
    def cross(L,R):
        return sum((marked[u] & R) << (N*u) for u in bits(L))
    def lits(m):
        return [i+1 for i in bits(m)]
    zeros = minima(cross(L,R) for L,R in shores)
    pool = IDPool(start_from=N*N+1)
    T = [pool.id() for _ in range(N)]
    cnf = [[T[0]]]  # global arc reversal
    endpoints = [[] for _ in range(N)]
    arcvars = []
    for u in range(N):
        for v in bits(marked[u]):
            assert u != v and not (adj[u] >> v & 1)
            x = 1+N*u+v
            endpoints[u].append(x)
            endpoints[v].append(x)
            arcvars.append(x)
            cnf.extend(([-x,T[u]],[-x,-T[v]]))
    for xs in endpoints:
        cnf.append(xs)
        cnf.extend([[-x,-y] for x,y in combinations(xs,2)])
    cnf.extend(lits(m) for m in zeros)

    # For every oriented base arc, conditionally require a private cut
    # if it runs from a matching tail to a matching head. All other
    # base arcs are degree-critical. Include singleton shores as well.
    empty = {}
    for u in range(N):
        for v in bits(adj[u]):
            if v <= u:
                continue
            rows = adj[:]
            rows[u] ^= 1 << v
            rows[v] ^= 1 << u
            common, ends = adj[u] & adj[v], (1 << u) | (1 << v)
            opts = [set(),set()]
            for S in deletions:
                if S & ends or common & ~S:
                    continue
                alive = ALL ^ S
                cs = components(rows,alive)
                A = next(c for c in cs if c >> u & 1)
                if A >> v & 1:
                    continue
                B = next(c for c in cs if c >> v & 1)
                for extra in unions([c for c in cs if c not in (A,B)]):
                    L = A | extra
                    R = alive ^ L
                    opts[0].add(cross(L,R))
                    opts[1].add(cross(R,L))
            for a,b,ms in ((u,v,opts[0]),(v,u,opts[1])):
                if 0 in ms:
                    continue
                clause = [-T[a],T[b]]
                for m in minima(ms):
                    if m not in empty:
                        g = empty[m] = pool.id()
                        cnf.extend([[-g,-x] for x in lits(m)])
                    clause.append(empty[m])
                cnf.append(clause)

    # First test a relaxation: all 72 base arcs critical; the nine
    # additions need only have individually separable endpoints.
    with Solver(name="g4", bootstrap_with=cnf) as solver:
        solver.conf_budget(30000)
        weak = solver.solve_limited()
        if weak is False:
            return "UNSAT even without added criticality"
        private = {x:[] for x in arcvars}
        for m in zeros:
            xs = lits(m)
            g = pool.id()
            if len(xs) > 1:
                for cl in CardEnc.atmost(xs,1,vpool=pool,encoding=EncType.seqcounter).clauses:
                    solver.add_clause([-g]+cl)
            for x in xs:
                private[x].append(g)
        for x,gs in private.items():
            solver.add_clause([-x]+gs)
        solver.conf_budget(50000)
        full = solver.solve_limited()
        if full:
            model = set(solver.get_model())
            matching = [divmod(x-1,N) for x in arcvars if x in model]
            assert audit(code,matching)
        return "base-only %s; full %s" % (weak,full)

counts = Counter()
for code in codes:
    status = test(code)
    counts[status] += 1
    print(code, status, flush=True)
print("independent direct-cut classification:", dict(counts), flush=True)
```
