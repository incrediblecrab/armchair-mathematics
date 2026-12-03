```python
from collections import Counter
from itertools import combinations
import gzip, json, tempfile
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

bases = """KHaKAD@CH_`o KQUc?C`CIO_w KJaGAC`CkO?p KHAMECoCGO``
KGEKAD`c?oco KHOKECocGW?p KIeKB?`CGC_p K`OkECoCGO_p
K@EMAD`K?Oo` KJaKACbC?O_b""".split()
N = 18
ALL = (1 << N) - 1
deletions = [sum(1 << x for x in s) for k in range(4)
             for s in combinations(range(N), k)]
assert len(deletions) == 988

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def parts(adj, alive):
    cs = []
    while alive:
        todo = alive & -alive
        alive ^= todo
        comp = todo
        while todo:
            b = todo & -todo
            todo ^= b
            new = alive & adj[b.bit_length()-1]
            alive ^= new
            todo |= new
            comp |= new
        cs.append(comp)
    return cs

def unions(cs):
    us = [0]
    for c in cs:
        us += [x | c for x in us]
    return us

def minimal(ms):
    out = []
    for m in sorted(set(ms), key=lambda x: (x.bit_count(), x)):
        if not any((p & m) == p for p in out):
            out.append(m)
    return out

def verify_and_save(code, E, adj, matching):
    out, inc = adj[:], adj[:]
    assert len(matching) == 9 and len(set(sum(([u,v] for u,v in matching), []))) == 18
    for u,v in matching:
        assert u != v and not (out[u] >> v & 1)
        out[u] |= 1 << v
        inc[v] |= 1 << u
    assert Counter((a.bit_count(), b.bit_count()) for a,b in zip(out,inc)) == {
        (4,5): 9, (5,4): 9}

    def tree(rows, root, alive):
        seen = todo = 1 << root
        parent = [-1]*N
        while todo:
            b = todo & -todo
            todo ^= b
            x = b.bit_length()-1
            new = rows[x] & alive & ~seen
            for y in bits(new):
                parent[y] = x
            seen |= new
            todo |= new
        return seen, parent

    trees, critical = [], []
    for S in deletions:
        alive = ALL ^ S
        root = next(bits(alive))
        f, p = tree(out, root, alive)
        r, q = tree(inc, root, alive)
        assert f == r == alive
        trees.append((S, root, p, q))
    for u in range(N):
        for v in list(bits(out[u])):
            out[u] ^= 1 << v
            for S in deletions:
                if S & ((1 << u) | (1 << v)):
                    continue
                U, _ = tree(out, u, ALL ^ S)
                if not (U >> v & 1):
                    break
            else:
                raise AssertionError(("noncritical", u, v))
            out[u] |= 1 << v
            W = ALL ^ (U | S)
            assert [(i,j) for i in bits(U) for j in bits(out[i] & W)] == [(u,v)]
            critical.append((u,v,S,U))
    assert len(trees) == 988 and len(critical) == 81
    cert = dict(graph6=code, edges=E, matching=matching, trees=trees, critical=critical)
    with tempfile.NamedTemporaryFile(prefix="cubic12-k4-", suffix=".json.gz",
                                     delete=False) as f:
        f.write(gzip.compress(json.dumps(cert).encode()))
        print("CERTIFICATE FILE", f.name)
    print("VERIFIED COUNTEREXAMPLE", code, E, matching, critical, flush=True)

def test(code):
    G = nx.from_graph6_bytes(code.encode())
    E = sorted(tuple(sorted(e)) for e in G.edges())
    I = {e:i for i,e in enumerate(E)}
    stars = [sum(1 << i for i,e in enumerate(E) if v in e) for v in range(12)]
    adj = [(stars[x] | stars[y]) ^ (1 << i) for i,(x,y) in enumerate(E)]
    assert all(x.bit_count() == 4 for x in adj)
    zero = []
    marked = [0]*N
    for S in deletions:
        alive = ALL ^ S
        cs = parts(adj, alive)
        if len(cs) > 1:
            for U in unions(cs):
                W = alive ^ U
                if U and W:
                    zero.append((U,W))
                    for u in bits(U):
                        marked[u] |= W
    pairs = [(u,v) for u in range(N) for v in bits(marked[u])]
    assert all(not (adj[u] >> v & 1) for u,v in pairs)
    def cross(U,W):
        return sum(1 << i for i,(u,v) in enumerate(pairs)
                   if (U >> u & 1) and (W >> v & 1))
    zero_masks = {cross(U,W) for U,W in zero}
    priv = {}
    for u in range(N):
        for v in bits(adj[u]):
            if v <= u:
                continue
            priv[u,v], priv[v,u] = set(), set()
            alt = adj[:]
            alt[u] ^= 1 << v
            alt[v] ^= 1 << u
            common = adj[u] & adj[v]
            ends = (1 << u) | (1 << v)
            for S in deletions:
                if S & ends or common & ~S:
                    continue
                cs = parts(alt, ALL ^ S)
                U = next(c for c in cs if c >> u & 1)
                if U >> v & 1:
                    continue
                W = next(c for c in cs if c >> v & 1)
                for extra in unions([c for c in cs if c != U and c != W]):
                    L = U | extra
                    R = ALL ^ (S | L)
                    # Singleton shores cannot witness a heavy base arc:
                    # all three deletions would be other base neighbors,
                    # leaving the nonadjacent matching partner alive.
                    if min(L.bit_count(), R.bit_count()) >= 2:
                        priv[u,v].add(cross(L,R))
                        priv[v,u].add(cross(R,L))
    aut = [[I[tuple(sorted((p[x],p[y])))] for x,y in E]
           for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    used, stats = set(), Counter()

    # With T the matching tails, every mixed cubic star contributes two
    # heavy base arcs, in addition to the nine heavy matching arcs.
    # Lemma 2.2 gives 9+2m <= 17. Conversely, deleting the minority edge
    # at each mixed star blocks every head-to-tail crossing, so m >= 4
    # and the four minority edges must be distinct.
    for others in combinations(range(1,N), 8):
        T = 1 + sum(1 << x for x in others)  # reversal fixes edge 0 in T
        mixed = [s for s in stars if (s & T) not in (0,s)]
        if len(mixed) != 4:
            continue
        stats["four_mixed"] += 1
        minority = [(s & T) if (s & T).bit_count() == 1 else s & ~T for s in mixed]
        if len(set(minority)) != 4:
            continue
        stats["distinct_minority"] += 1
        if T in used:
            continue
        for perm in aut:
            P = sum(1 << perm[i] for i in bits(T))
            used.add(P if P & 1 else ALL ^ P)
        stats["orbits"] += 1
        C = sum(1 << i for i,(u,v) in enumerate(pairs) if T >> u & 1 and not (T >> v & 1))
        inc = [sum(1 << i for i in bits(C) if u in pairs[i]) for u in range(N)]
        if 0 in inc or any(not (m & C) for m in zero_masks):
            stats["uncovered"] += 1
            continue
        pool = IDPool(start_from=len(pairs)+1)
        cnf = []
        def lits(m):
            return [i+1 for i in bits(m)]
        for m in inc:
            xs = lits(m)
            cnf.append(xs)
            cnf.extend([[-i,-j] for i,j in combinations(xs,2)])

        # Hitting every projected zero-base crossing mask is exactly
        # strong connectivity. Only inclusion-minimal masks are needed:
        # any sole crossing in a superset is also sole in its hit subset.
        # This stage uses the actual 988 deletions, not the turn-2 formula.
        witness = {i+1:[] for i in bits(C)}
        for m in minimal(z & C for z in zero_masks):
            xs = lits(m)
            cnf.append(xs)
            gate = pool.id()
            if len(xs) > 1:
                amo = CardEnc.atmost(xs, 1, vpool=pool, encoding=EncType.seqcounter)
                cnf.extend([[-gate]+cl for cl in amo.clauses])
            for i in xs:
                witness[i].append(gate)
        cnf.extend([[-i]+gs for i,gs in witness.items()])

        # For a base arc, the retained reverse arc points backwards.
        # Some enumerated cut must contain NO added forward crossing.
        empty_gate = {}
        heavy = [(u,v) for u in bits(T) for v in bits(adj[u] & ~T)]
        assert len(heavy) == 8
        for u,v in heavy:
            opts = {m & C for m in priv[u,v]}
            if 0 in opts:
                continue
            opts = minimal(m for m in opts if all(a & ~m for a in inc))
            if not opts:
                stats["no_base_witness"] += 1
                break
            choice = []
            for m in opts:
                if m not in empty_gate:
                    g = empty_gate[m] = pool.id()
                    cnf.extend([[-g,-i] for i in lits(m)])
                choice.append(empty_gate[m])
            cnf.append(choice)
        else:
            with Solver(name="g4", bootstrap_with=cnf) as solver:
                if solver.solve():
                    model = set(solver.get_model())
                    matching = [pairs[i] for i in bits(C) if i+1 in model]
                    verify_and_save(code, E, adj, matching)
                    return True, stats
            stats["full_UNSAT"] += 1
    assert stats["orbits"] == sum(stats[x] for x in ("uncovered","no_base_witness","full_UNSAT"))
    return False, stats

total = Counter()
for code in bases:
    sat, stats = test(code)
    print(code, "SAT" if sat else "excluded", dict(stats), flush=True)
    total.update(stats)
    if sat:
        break
else:
    print("All 10 added-critical survivors excluded. Totals:", dict(total), flush=True)
```
