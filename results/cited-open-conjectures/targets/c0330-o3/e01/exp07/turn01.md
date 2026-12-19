```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from math import comb
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import ITotalizer

def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b

def match_join(F, V):
    V = tuple(V)
    for t in range(1, len(V)):
        for X in combinations(V, t):
            if V[0] not in X:
                continue
            Y = set(V).difference(X)
            if (all(F.has_edge(x, y) for x in X for y in Y)
                and all(sum(F.has_edge(u, v) for v in Z) <= 1
                        for Z in (X, Y) for u in Z)):
                return True
    return False

def exceptions(F, limit):
    V = tuple(F)
    for d in range(limit + 1):
        for D in combinations(V, d):
            if match_join(F, [v for v in V if v not in D]):
                return d
    return None

# Each template is a labeled K_s join P4. Its three optional pairs
# form a P4 too, since the complement of P4 on its four vertices is P4.
def templates(s, m):
    n = s + m
    ext = list(combinations(range(m), 2))
    E = {(i, s+j): 1 << (i*m+j) for i in range(s) for j in range(m)}
    E.update({(s+i, s+j): 1 << (s*m+h) for h, (i,j) in enumerate(ext)})
    E.update({ij: 0 for ij in combinations(range(s), 2)})
    def pair(i, j):
        return E[min(i,j), max(i,j)]
    T = set()
    for U in combinations(range(n), s+4):
        complete = sum(E[ij] for ij in combinations(U, 2))
        for P in combinations(U, 4):
            for a,b,c,d in permutations(P):
                if a < d:
                    T.add(complete & ~(pair(a,b) | pair(b,c) | pair(c,d)))
    groups = defaultdict(list)
    full = (1 << (s*m)) - 1
    for z in T:
        groups[z >> (s*m)].append(z & full)
    return ext, groups

def minimal(terms, w):
    # Discard supersets; a smaller edge requirement is already sufficient.
    occ = [0]*w
    kept, indexed = [], 0
    full = (1 << w)-1
    for z in sorted(terms, key=int.bit_count):
        possible = indexed
        for b in bits(full ^ z):
            possible &= ~occ[b.bit_length()-1]
            if not possible:
                break
        if possible:
            continue
        tag = 1 << len(kept)
        kept.append(z)
        indexed |= tag
        for b in bits(z):
            occ[b.bit_length()-1] |= tag
    return kept

def direct_certificate(F, s, m, spokes):
    G = nx.complete_graph(s)
    G.add_nodes_from(range(s, s+m))
    G.add_edges_from((s+i,s+j) for i,j in F.edges())
    G.add_edges_from((i,s+j) for i in range(s) for j in range(m)
                     if spokes >> (i*m+j) & 1)
    def witness():
        for C in combinations(G, s):
            if not all(G.has_edge(u,v) for u,v in combinations(C,2)):
                continue
            common = set.intersection(*(set(G[u]) for u in C))
            for P in permutations(sorted(common),4):
                if all(G.has_edge(u,v) for u,v in zip(P,P[1:])):
                    return C,P
        return None
    assert witness() is None
    missing = list(nx.non_edges(G))
    cert = {}
    for u,v in missing:
        G.add_edge(u,v)
        cert[u,v] = witness()
        assert cert[u,v] is not None
        G.remove_edge(u,v)
    return G.number_of_edges(), sorted(G.edges()), cert

def test(F, s, m, ext, groups):
    w = s*m
    holes = sum(1 << h for h,ij in enumerate(ext) if not F.has_edge(*ij))
    B = comb(s,2) + s*m + (m+3)//2
    fixed = comb(s,2) + F.number_of_edges()
    budget = B-fixed
    fam = {b:set() for b in (0,*bits(holes))}
    for outside, terms in groups.items():
        bad = outside & holes
        if bad in fam:
            fam[bad].update(terms)
    if 0 in fam[0] or any(not fam[b] for b in bits(holes)) or budget < 0:
        return 0
    base = minimal(fam[0], w)
    with Solver(name='g4') as S:
        top = w
        def new():
            nonlocal top
            top += 1
            return top
        term_ids = {}
        def term(z):
            if z not in term_ids:
                h = term_ids[z] = new()
                for b in bits(z):
                    S.add_clause([-h,b.bit_length()])
            return term_ids[z]
        spoke_repairs = [[] for _ in range(w)]
        for z in base:
            S.add_clause([-b.bit_length() for b in bits(z)])
            for b in bits(z):
                spoke_repairs[b.bit_length()-1].append(term(z ^ b))
        for j,L in enumerate(spoke_repairs):
            S.add_clause([j+1]+L)
        for b in bits(holes):
            S.add_clause([term(z) for z in minimal(fam[b],w)])

        # Core vertices are interchangeable before the spokes are chosen.
        for i in range(s-1):
            prefix = None
            for j in range(m):
                a, b = 1+i*m+j, 1+(i+1)*m+j
                p = [] if prefix is None else [-prefix]
                S.add_clause(p+[-a,b])
                nxt = new()
                S.add_clause(p+[a,b,nxt])
                S.add_clause(p+[-a,-b,nxt])
                prefix = nxt

        with ITotalizer(lits=list(range(1,w+1)), ubound=min(budget,w),
                        top_id=top) as total:
            S.append_formula(total.cnf.clauses)
            for lim in (budget-1,budget):
                if lim < 0:
                    continue
                if S.solve(assumptions=[] if lim >= w else [-total.rhs[lim]]):
                    model = set(S.get_model())
                    mask = sum(1 << j for j in range(w) if j+1 in model)
                    e, edges, cert = direct_certificate(F,s,m,mask)
                    assert e <= fixed+lim
                    if e < B:
                        print("STRICT", dict(s=s,k=4,n=s+m,edges=edges,
                                             e=e,RHS=B,repairs=cert), flush=True)
                        return 2
                    return 1
    return 0

start = monotonic()
atlas = nx.graph_atlas_g()
for s,m,max_d in [(4,5,3),(5,5,3),(4,7,0)]:
    ext, groups = templates(s,m)
    counts = defaultdict(Counter)
    examples = {}
    for F in atlas:
        if len(F) != m:
            continue
        d = exceptions(F,max_d)
        if d is None:
            continue
        status = test(F,s,m,ext,groups)
        counts[d][status] += 1
        if status == 1 and d not in examples:
            examples[d] = sorted(F.edges())
        if status == 2:
            raise SystemExit
    print("s,m,RHS =",s,m,comb(s,2)+s*m+(m+3)//2,
          "by minimum exceptional count: (no solution <= RHS, equality, strict) =",
          {d:tuple(c[i] for i in range(3)) for d,c in sorted(counts.items())},
          "peripheral equality examples =",examples,
          "seconds =",round(monotonic()-start,1),flush=True)
```
