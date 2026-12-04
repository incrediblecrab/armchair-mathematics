```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic
import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def canonical(R):
    sig = [(len(q), tuple(sorted(len(R[u]) for u in q))) for q in R]
    freq = Counter(sig)
    first = min(freq, key=lambda x:(freq[x],x))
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

def separators(R):
    sets = list(map(set,R))
    out = []
    for v,q in enumerate(R):
        for j,u in enumerate(q):
            if u<=v:
                continue
            for w in sets[v] & sets[u]:
                if w>u and w not in (q[j-1],q[(j+1)%len(q)]):
                    out.append({v,u,w})
    return out

def expand(R, target4=False):
    w = len(R)
    vs = set(range(w))
    if target4:
        for tri in separators(R):
            vs &= tri
            if not vs:
                return
    for v in sorted(vs):
        row = R[v]
        for j in range(len(row)):
            q = row[j:]+row[:j]
            a = q[0]
            for r in range(min(2,len(q)-2)+1):
                if target4 and (r==0 or len(q)-r<3):
                    continue
                b = q[r+1]
                V = list(R)
                V[v] = (a,w)+q[r+1:]
                V.append(q[:r+2]+(v,))
                for end,after in ((a,0),(b,1)):
                    k = R[end].index(v)+after
                    V[end] = R[end][:k]+(w,)+R[end][k:]
                for u in q[1:r+1]:
                    V[u] = tuple(w if x==v else x for x in R[u])
                if target4 and separators(V):
                    continue
                yield tuple(V)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

@lru_cache(None)
def subsets(n,a):
    return np.array([[u*n+v for u,v in combinations(U,2)]
                     for U in combinations(range(n),a+1)],dtype=np.int16)

def roots(R,a,lo,hi,triangle_cap):
    n = len(R)
    E = sorted((u,v) for u,row in enumerate(R) for v in row if u<v)
    m = len(E)
    ei = {e:i for i,e in enumerate(E)}
    lookup = np.zeros(n*n,np.int64)
    for i,(u,v) in enumerate(E):
        lookup[n*u+v] = 1<<i
    raw = set(np.bitwise_or.reduce(lookup[subsets(n,a)],axis=1).tolist())
    if 0 in raw:
        return
    inv = [[] for _ in E]
    minimal = []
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
    tvars = []
    for u,v,w in combinations(range(n),3):
        triangle = [(u,v),(v,w),(u,w)]
        if all(e in ei for e in triangle):
            top += 1
            tvars.append(top)
            clauses.append([top]+[-ei[e]-1 for e in triangle])
    edgevars = list(range(1,m+1))
    for fn,lits,bound in ((CardEnc.atleast,edgevars,lo),(CardEnc.atmost,edgevars,hi),
                          (CardEnc.atmost,tvars,triangle_cap)):
        if fn==CardEnc.atmost and bound>=len(lits):
            continue
        enc = fn(lits=lits,bound=bound,top_id=top,encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        clauses.extend(enc.clauses)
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
            assert sum(nx.triangles(G).values())//3<=triangle_cap
            if nx.is_biconnected(G):
                yield G

# Every triangle of a subgraph of a 4-connected triangulation is facial
# in the inherited embedding. For a 3-connected root its embedding is
# unique. Conversely, every 3-connected alpha-critical root other than a
# wheel embeds in a 4-connected triangulation on the same vertices:
# (1) A separating triangle would be a clique cutset. For a clique C let
# B=sum alpha(D) over components D of G-C. With v in C selected, the best
# size is B+1-sum_D[alpha(D)-alpha(D-N(v))]. Criticality of each edge
# from v to D requires its deficit to be 1 and every other deficit 0.
# Hence v cannot attach to two components. For a separating triangle,
# 3-connectivity would require each component to attach to all three.
# (2) In a 3-connected plane graph every face is an induced cycle.
# An ear diagonal across a nontriangular face is safe unless its ends
# have an outside common neighbor (other than the other ear in a square,
# which is also safe). If all ears are unsafe, the outside two-edge
# paths for consecutive ears interlace, forcing the same outside middle
# vertex throughout. Absence of separating triangles then makes the
# whole graph a wheel. A nonwheel 3-connected spanning graph cannot
# become a wheel by adding edges, since every rim vertex has degree 3.
start = monotonic()
_,emb = nx.check_planarity(nx.complete_graph(4))
R = tuple(tuple(emb.neighbors_cw_order(v)) for v in range(4))
assert len(list(roots(R,1,6,6,4)))==1
layer = [R]
for n,expected in [(5,1),(6,2),(7,5),(8,14),(9,50),(10,233),(11,1249),
                   (12,7595),(13,49566),(14,None)]:
    distinct = {}
    for R in layer:
        for V in expand(R,target4=(n==14)):
            key = canonical(V)
            if key not in distinct:
                distinct[key] = V
    if expected is not None:
        assert len(distinct)==expected
    layer = [v for k,v in sorted(distinct.items())]
    print("order",n,"hosts",len(layer),"4-connected only" if n==14 else "all",
          "elapsed",round(monotonic()-start,1),flush=True)

models = Counter()
found = []
done = 0
for R in layer:
    for a,lo,hi in [(4,28,29),(5,24,27)]:
        d = 14-2*a
        for G in roots(R,a,lo,hi,2*d-2):
            models[a,G.number_of_edges()] += 1
            if any(nx.is_isomorphic(G,H) for H in found):
                continue
            found.append(G)
            E = sorted(tuple(sorted(e)) for e in G.edges())
            _,emb = nx.check_planarity(G)
            seen = set()
            F = [len(emb.traverse_face(u,v,seen)) for u in G for v in G[u]
                 if (u,v) not in seen]
            tau = min(sum(((s>>u) ^ (s>>v)) & 1 == 0 for u,v in E)
                      for s in range(1<<13))
            print("root",len(found),"a,d,m,tau",a,d,len(E),tau,
                  "connectivity",nx.node_connectivity(G),
                  "one embedding face lengths",sorted(F),"edges",E,flush=True)
    done += 1
    if done%400==0:
        print("hosts tested",done,"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>272:
        break
print("completed prefix",done,"of",len(layer),"models",sorted(models.items()),
      "distinct roots",len(found),flush=True)
```
