```python
from collections import Counter
from itertools import combinations
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def canonical(R):
    sig = [(len(q), tuple(sorted(len(R[u]) for u in q))) for q in R]
    freq = Counter(sig)
    first = min(freq, key=lambda x: (freq[x], x))
    best = None
    for v,q in enumerate(R):
        if sig[v] != first:
            continue
        second = min(sig[u] for u in q)
        for u in q:
            if sig[u] != second:
                continue
            for sign in (1,-1):
                order, anchor, ids = [v], [u], [-1]*len(R)
                ids[v] = 0
                word = bytearray()
                for j,x in enumerate(order):
                    p = R[x]
                    start = p.index(anchor[j])
                    word.append(len(p))
                    for h in range(len(p)):
                        y = p[(start+sign*h)%len(p)]
                        if ids[y]<0:
                            ids[y] = len(order)
                            order.append(y)
                            anchor.append(x)
                        word.append(ids[y])
                if best is None or word<best:
                    best = word
    return bytes(best)

def expand(R):
    w = len(R)
    for v,row in enumerate(R):
        for j in range(len(row)):
            q = row[j:]+row[:j]
            a = q[0]
            for r in range(min(2,len(q)-2)+1):
                b = q[r+1]
                V = list(R)
                V[v] = (a,w)+q[r+1:]
                V.append(q[:r+2]+(v,))
                for end,after in ((a,0),(b,1)):
                    k = R[end].index(v)+after
                    V[end] = R[end][:k]+(w,)+R[end][k:]
                for u in q[1:r+1]:
                    V[u] = tuple(w if x==v else x for x in R[u])
                yield tuple(V)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def card(clauses,top,lits,bound,fn):
    enc = fn(lits=lits,bound=bound,top_id=top,encoding=EncType.seqcounter)
    clauses.extend(enc.clauses)
    return max(top,enc.nv)

@lru_cache(None)
def subsets(n,a):
    return np.array([[u*n+v for u,v in combinations(U,2)]
                     for U in combinations(range(n),a+1)],dtype=np.int16)

def roots(R,a,lo,hi):
    n = len(R)
    E = sorted((u,v) for u,row in enumerate(R) for v in row if u<v)
    m = len(E)
    lookup = np.zeros(n*n,np.int64)
    for i,(u,v) in enumerate(E):
        lookup[n*u+v] = 1<<i
    raw = set(np.bitwise_or.reduce(lookup[subsets(n,a)],axis=1).tolist())
    if 0 in raw:
        return
    minimal,inv = [],[[] for _ in E]
    for s in sorted(raw,key=int.bit_count):
        ids = list(bits(s))
        if not any((old & s)==old for i in ids for old in inv[i]):
            minimal.append(s)
            inv[ids[0]].append(s)
    clauses = [[i+1 for i in bits(s)] for s in minimal]
    private = [[] for _ in E]
    for s in minimal:
        for i in bits(s):
            private[i].append(s ^ (1<<i))
    aux,top = {},m
    for i,opts in enumerate(private):
        if 0 in opts:
            continue
        c = [-i-1]
        for s in opts:
            if s.bit_count()==1:
                c.append(-s.bit_length())
            else:
                if s not in aux:
                    top += 1
                    aux[s] = top
                    clauses.extend([[-top,-j-1] for j in bits(s)])
                c.append(aux[s])
        clauses.append(c)
    for v in range(n):
        inc = [i+1 for i,e in enumerate(E) if v in e]
        clauses.extend(list(c) for c in combinations(inc,len(inc)-2))
    edgevars = list(range(1,m+1))
    top = card(clauses,top,edgevars,lo,CardEnc.atleast)
    top = card(clauses,top,edgevars,hi,CardEnc.atmost)
    with Solver(name='g4',bootstrap_with=clauses) as solver:
        while solver.solve():
            model = [i for i in solver.get_model() if 1<=i<=m]
            solver.add_clause([-i for i in model])
            keep = sum(1<<(i-1) for i in model)
            hit = {s & keep for s in raw}
            assert 0 not in hit and all((1<<(i-1)) in hit for i in model)
            G = nx.Graph()
            G.add_nodes_from(range(n))
            G.add_edges_from(E[i-1] for i in model)
            if nx.is_biconnected(G):
                yield G

# Upper-triangular adjacency lists of the seven roots already discovered.
known = [
 [[6,8,12],[2,9,10,11,12],[3,7,10,11],[4,7,11],[5,11],[6,9],[9,12],[8,10],[10],[12]],
 [[6,8,12],[2,9,10,12],[3,7,10],[4,7,11],[5,11],[6,9],[9,12],[8,10,11],[10,11],[12]],
 [[6,8,11,12],[2,9,10,12],[3,7,10],[4,7,11],[5,11],[6,9],[9,12],[8,10],[10,11],[12]],
 [[1,6,8,9,12],[2,8,9,11],[7,8,11],[4,10,11,12],[5,11],[6,9],[9,12],[8,10],[],[],[12]],
 [[1,6,8,9,12],[2,8,9],[3,7,8],[4,7,11],[5,11],[6,9],[9,12],[8,10,11],[],[],[11,12]],
 [[6,8,10,12],[2,8,9,12],[3,7,8],[4,7,11],[5,11],[6,9],[9,12],[10,11],[10],[12],[11]],
 [[6,8,10,12],[2,3,9,11],[3,7,11],[4,7],[5,10],[6,9],[9,12],[8,10],[10,12],[11],[],[12]],
]
found = [nx.Graph([(i,j) for i,row in enumerate(rows) for j in row]) for rows in known]
assert all(len(G)==13 and G.number_of_edges()==25 for G in found)
assert all(not nx.is_isomorphic(G,H) for G,H in combinations(found,2))

_,emb = nx.check_planarity(nx.complete_graph(4))
R = tuple(tuple(emb.neighbors_cw_order(v)) for v in range(4))
assert len(list(roots(R,1,6,6)))==1
layer = [R]
for n,expected in [(5,1),(6,2),(7,5),(8,14),(9,50),(10,233),(11,1249),
                   (12,7595),(13,49566)]:
    distinct = {}
    for R in layer:
        for V in expand(R):
            key = canonical(V)
            if key not in distinct:
                distinct[key] = V
    assert len(distinct)==expected
    layer = [v for k,v in sorted(distinct.items())]
models = Counter()
for R in layer[48315:]:
    for a,lo,hi in [(4,25,26),(5,21,24)]:
        for G in roots(R,a,lo,hi):
            models[a,G.number_of_edges()] += 1
            if not any(nx.is_isomorphic(G,H) for H in found):
                found.append(G)
                print("additional root",len(found),sorted(tuple(sorted(e)) for e in G.edges()),flush=True)
print("remaining 1251 triangulations complete; models",sorted(models.items()),
      "all 49566: distinct roots",len(found),flush=True)

def face_opt(G):
    # For non-3-connected graphs, minimize odd faces over ALL embeddings.
    # A collection of simple cycles forms the faces of a sphere embedding
    # iff every edge occurs twice, the corners at each vertex form a single
    # link cycle, and Euler's formula holds. The link cut clauses enforce
    # connectedness; two occurrences per edge already enforce degree two.
    n,m = len(G),G.number_of_edges()
    nf = m-n+2
    ellmax = 2*m-3*(nf-1)
    cycles = []
    def visit(path):
        u = path[-1]
        for v in G[u]:
            if v==path[0]:
                if len(path)>=3 and path[1]<u:
                    cycles.append(tuple(path))
            elif v>path[0] and v not in path and len(path)<ellmax:
                visit(path+[v])
    for v in G:
        visit([v])
    uses = {tuple(sorted(e)):[] for e in G.edges()}
    corners = {v:[] for v in G}
    top = len(cycles)
    clauses = []
    for j,c in enumerate(cycles,1):
        for i,v in enumerate(c):
            u,w = c[i-1],c[(i+1)%len(c)]
            uses[tuple(sorted((v,w)))].append(j)
            corners[v].append((u,w,j))
    for ids in uses.values():
        top = card(clauses,top,ids,2,CardEnc.equals)
    for v in G:
        N = sorted(G[v])
        for z in range(1,1<<(len(N)-1)):
            side = {u for i,u in enumerate(N) if z&(1<<i)}
            clauses.append([j for u,w,j in corners[v] if (u in side)!=(w in side)])
    top = card(clauses,top,list(range(1,len(cycles)+1)),nf,CardEnc.equals)
    odds = [i for i,c in enumerate(cycles,1) if len(c)%2]
    for bound in range(0,nf+1,2):
        test = []
        card(test,top,odds,bound,CardEnc.atmost)
        with Solver(name="g4",bootstrap_with=clauses+test) as solver:
            if solver.solve():
                chosen = [cycles[j-1] for j in solver.get_model() if 1<=j<=len(cycles)]
                assert len(chosen)==nf and sum(len(c)%2 for c in chosen)==bound
                return bound
    raise AssertionError("no sphere embedding found")

for j,G in enumerate(found,1):
    E = sorted(tuple(sorted(e)) for e in G.edges())
    n,m = len(G),len(E)
    ebit = [(1<<u)|(1<<v) for u,v in E]
    hits = [(s.bit_count(),sum(1<<i for i,p in enumerate(ebit) if s&p==p))
            for s in range(1<<n)]
    a = max(cardinality for cardinality,hit in hits if not hit)
    assert {hit for cardinality,hit in hits if cardinality==a+1 and hit.bit_count()==1} == {
        1<<i for i in range(m)}
    d = n-2*a
    planar,emb = nx.check_planarity(G)
    assert planar
    seen,face,lengths = set(),{},[]
    for u,v in E:
        for s,t in ((u,v),(v,u)):
            if (s,t) not in seen:
                f = emb.traverse_face(s,t,seen)
                for x,y in zip(f,f[1:]+f[:1]):
                    face[x,y] = len(lengths)
                lengths.append(len(f))
    T = sum(1<<i for i,L in enumerate(lengths) if L%2)
    gens = [(1<<face[u,v])^(1<<face[v,u]) for u,v in E]
    dist = {0:0}
    for g in gens:
        old = dist.copy()
        for z,cost in old.items():
            dist[z^g] = min(dist.get(z^g,m+1),cost+1)
    tau = dist[T]
    tc = min(sum((s&p).bit_count()!=1 for p in ebit) for s in range(1<<(n-1)))
    assert tc==tau
    kappa = nx.node_connectivity(G)
    omin = T.bit_count() if kappa>=3 else face_opt(G)
    # Every nonseparating triangle is independently forced to be facial.
    forced = sum(nx.is_connected(G.subgraph(set(G)-set(c)))
                 for c in combinations(G,3) if all(G.has_edge(u,v) for u,v in combinations(c,2)))
    assert omin>=forced
    print("root",j,"alpha,d,tau",a,d,tau,"connectivity",kappa,
          "face lengths",sorted(lengths),"forced facial triangles",forced,
          "minimum odd faces over embeddings",omin,
          "whole-root T-join prunes",7*(tau-d)>m-n-2*d-2,
          "all planar even-split descendants face-pruned",omin>=2*d,flush=True)
```
