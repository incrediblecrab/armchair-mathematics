```python
from collections import Counter, defaultdict, deque
from itertools import combinations
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Search smaller *roots* whose entire families of planar vertex splits and
# subdivisions could pass. In a connected alpha-critical graph other than a
# triangle, the neighbors x,z of a degree-two vertex y cannot be adjacent
# or have another common neighbor w: criticality of xw would require an
# independent set in G-xw containing x,w, but x could be replaced by y.
# For adjacent x,z use any other incident edge at x or z the same way.
# Contract x-y-z to one vertex. Alpha falls by one: a set using at most
# one endpoint can use y instead, while two endpoints represent the merged
# vertex. This identity also holds after deleting any surviving edge, so
# criticality is preserved. Both d and r=m-n are invariant.
#
# The contraction preserves face parities in the induced plane embedding:
# it removes two boundary edges from each incident face. Let o be the
# number of odd faces. In a final simple biconnected graph of odd girth
# >=2k+3, 2E >= 4(r+2)+(2k-1)o. If o>=2d, this gives
# 2(A-kd) >= r+4-2d. The earlier T-join test already needs r>=2d+2.
# Thus every surviving root must have o<=2d-2 in SOME embedding.
# For a simple root, o >= #triangular faces >= 4(r+2)-2m. Hence
#     n+2d+2 <= m <= 2n+d-5,   in particular alpha(root)>=4.
# These conditions cover arbitrary planar splits, not only subdivisions
# of the tested roots with their original sets of branch vertices.

def triangulations(n):
    def insert(G):
        deg = dict(G.degree())
        sig = tuple(sorted((deg[v], tuple(sorted(deg[w] for w in G[v]))) for v in G))
        bucket = seen[sig]
        if any(nx.is_isomorphic(G, H) for H in bucket):
            return False
        bucket.append(G)
        return True

    G = nx.complete_graph(4)
    for v in range(4, n):
        _, emb = nx.check_planarity(G)
        f = emb.traverse_face(0, next(iter(G[0])))
        G.add_edges_from((v, w) for w in f)
    seen = defaultdict(list)
    insert(G)
    queue = deque([G])
    while queue:
        G = queue.popleft()
        yield G
        _, emb = nx.check_planarity(G)
        for u, v in G.edges():
            x, z = emb.traverse_face(u,v)[2], emb.traverse_face(v,u)[2]
            if x == z or G.has_edge(x,z):
                continue
            H = G.copy()
            H.remove_edge(u,v)
            H.add_edge(x,z)
            if insert(H):
                queue.append(H)

def roots(T, a, lo, hi):
    # A spanning subgraph has alpha<=a iff its edges hit every (a+1)-set.
    # It is edge-minimal with that property iff every selected edge has a
    # private (a+1)-set. Thus SAT enumerates actual alpha-critical graphs,
    # not merely graphs having small alpha. Edge variables are projected.
    E = sorted(tuple(sorted(e)) for e in T.edges())
    m = len(E)
    incident = [[i+1 for i,e in enumerate(E) if v in e] for v in T]
    pairs = {(1<<u)|(1<<v): i for i,(u,v) in enumerate(E)}
    clauses, witnesses = [], [[] for _ in E]
    for U in combinations(range(len(T)), a+1):
        ids = [pairs[p] for u,v in combinations(U,2)
               if (p := ((1<<u)|(1<<v))) in pairs]
        if not ids:
            return
        clauses.append([i+1 for i in ids])
        mask = sum(1<<i for i in ids)
        for i in ids:
            witnesses[i].append(mask ^ (1<<i))
    top = m
    for i, options in enumerate(witnesses):
        minimal = []
        for mask in sorted(set(options), key=int.bit_count):
            if not any((old & mask) == old for old in minimal):
                minimal.append(mask)
        if 0 in minimal:
            continue
        row = [-i-1]
        for mask in minimal:
            if mask.bit_count() == 1:
                row.append(-mask.bit_length())
            else:
                top += 1
                row.append(top)
                while mask:
                    bit = mask & -mask
                    clauses.append([-top,-bit.bit_length()])
                    mask ^= bit
        clauses.append(row)
    for row, bound, is_min in [(r,3,True) for r in incident] + [
        (list(range(1,m+1)),lo,True),(list(range(1,m+1)),hi,False)]:
        enc = (CardEnc.atleast if is_min else CardEnc.atmost)(
            lits=row, bound=bound, top_id=top, encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        clauses.extend(enc.clauses)
    with Solver(name='g4', bootstrap_with=clauses) as s:
        while s.solve():
            model = {i for i in s.get_model() if 1 <= i <= m}
            H = nx.Graph()
            H.add_nodes_from(T)
            H.add_edges_from(E[i-1] for i in model)
            # Supersets cannot be distinct edge-minimal covers.
            s.add_clause([-i for i in model])
            if not nx.is_biconnected(H):
                continue
            # Verify returned SAT objects directly, independently of auxiliaries.
            edge = {frozenset(e) for e in H.edges()}
            private = set()
            for U in combinations(H, a+1):
                hit = [p for p in map(frozenset, combinations(U,2)) if p in edge]
                assert hit
                if len(hit)==1:
                    private.add(hit[0])
            assert private == edge and lo <= len(edge) <= hi
            yield H

# Positive control: unique four-terminal trivalent alpha-critical graph.
assert len(list(roots(nx.complete_graph(4),1,6,6))) == 1
start = monotonic()
for n in range(4,12):
    ranges = []
    for a in range((n+3)//4, (n-2)//2+1):
        d = n-2*a
        lo, hi = max((3*n+1)//2, n+2*d+2), min(3*n-6, 2*n+d-5)
        if lo<=hi:
            ranges.append((a,d,lo,hi))
    print("root n",n,"eligible (a,d,m_min,m_max)",ranges,flush=True)
    if not ranges:
        continue
    found = defaultdict(list)
    models = Counter()
    complete = True
    tested = 0
    for T in triangulations(n):
        for a,d,lo,hi in ranges:
            for H in roots(T,a,lo,hi):
                key = (a,d,H.number_of_edges())
                models[key] += 1
                if not any(nx.is_isomorphic(H,J) for J in found[key]):
                    found[key].append(H)
                    print("new root",n,key,"edges",
                          sorted(tuple(sorted(e)) for e in H.edges()),flush=True)
        tested += 1
        if monotonic()-start > 255:
            complete = False
            break
    if complete:
        assert tested == {10:233,11:1249}[n]
    print("order",n,"triangulations tested",tested,"complete",complete,
          "root models",sorted(models.items()),"nonisomorphic roots",
          sorted((k,len(v)) for k,v in found.items()),flush=True)
    if not complete:
        break
```
