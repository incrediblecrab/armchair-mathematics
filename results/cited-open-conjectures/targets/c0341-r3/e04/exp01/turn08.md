```python
from collections import Counter
from itertools import combinations
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
import networkx as nx

# Generate plane triangulations by undoing contraction at a vertex of
# degree <=5. Such a vertex has a contractible incident edge: the chords
# between its cyclically ordered neighbors do not cross, so some neighbor
# is incident to no chord. Its only common neighbors with v are the two
# facial ones. After contraction, undoing the move transfers <=2 exclusive
# neighbors and keeps two shared neighbors.
def code(R):
    n = len(R)
    deg = list(map(len,R))
    sig = [(deg[v],tuple(sorted(deg[u] for u in row))) for v,row in enumerate(R)]
    freq = Counter(sig)
    sd = min(freq,key=lambda s:(freq[s],s))
    best = None
    for v in range(n):
        if sig[v] != sd:
            continue
        row = R[v]
        su = min(sig[u] for u in row)
        for u in row:
            if sig[u] != su:
                continue
            for sign in (1,-1):
                order, anchor = [v], [u]
                ids = [-1]*n
                ids[v] = 0
                word = bytearray()
                for j,x in enumerate(order):
                    q = R[x]
                    start = q.index(anchor[j])
                    word.append(len(q))
                    for h in range(len(q)):
                        y = q[(start+sign*h)%len(q)]
                        if ids[y]<0:
                            ids[y] = len(order)
                            order.append(y)
                            anchor.append(x)
                        word.append(ids[y])
                if best is None or word < best:
                    best = word
    return bytes(best)

def expand(R):
    w = len(R)
    for v,row in enumerate(R):
        D = len(row)
        for j in range(D):
            q = row[j:] + row[:j]
            a = q[0]
            for r in range(min(2,D-2)+1):
                b = q[r+1]
                V = list(R)
                V[v] = (a,w) + q[r+1:]
                V.append(q[:r+2] + (v,))
                for end,after in [(a,False),(b,True)]:
                    k = R[end].index(v)+int(after)
                    V[end] = R[end][:k]+(w,)+R[end][k:]
                for u in q[1:r+1]:
                    V[u] = tuple(w if x==v else x for x in R[u])
                yield tuple(V)

def edgecritical(R,a,lo,hi):
    n = len(R)
    E = sorted((v,u) for v,row in enumerate(R) for u in row if v<u)
    m = len(E)
    bit = [[0]*n for _ in range(n)]
    for i,(u,v) in enumerate(E):
        bit[u][v] = bit[v][u] = 1<<i
    def bits(x):
        while x:
            t = x & -x
            yield t.bit_length()
            x ^= t

    # Delete redundant (a+1)-set clauses BEFORE encoding criticality:
    # if a selected e privately hits a clause, it privately hits every
    # inclusion-minimal subclause thereof. Only the minimal ones matter.
    raw = set()
    for U in combinations(range(n),a+1):
        mask = sum(bit[u][v] for u,v in combinations(U,2))
        if not mask:
            return
        raw.add(mask)
    minimal = []
    inv = [[] for _ in E]
    for mask in sorted(raw,key=int.bit_count):
        ids = list(bits(mask))
        if any(s & mask == s for i in ids for s in inv[i-1]):
            continue
        minimal.append(mask)
        inv[ids[0]-1].append(mask)
    forced = sum(s for s in minimal if not s & (s-1))
    if forced.bit_count()>hi:
        return
    support = 0
    for s in minimal:
        support |= s
    if support.bit_count()<lo:
        return
    clauses = [list(bits(s)) for s in minimal]
    private = [[] for _ in E]
    for s in minimal:
        for i in bits(s):
            private[i-1].append(s ^ (1<<(i-1)))
    top = m
    conjunction = {}
    for i,opts in enumerate(private,1):
        if 0 in opts:
            continue
        row = [-i]
        for s in opts:
            if not s & (s-1):
                row.append(-s.bit_length())
            else:
                if s not in conjunction:
                    top += 1
                    conjunction[s] = top
                    clauses.extend([[-top,-j] for j in bits(s)])
                row.append(conjunction[s])
        clauses.append(row)
    for v in range(n):
        ids = [bit[u][v].bit_length() for u in R[v]]
        if sum(bool(support & (1<<(i-1))) for i in ids)<3:
            return
        # A k-element set has at least 3 selected iff it hits each
        # (k-2)-element subset. Degrees here are small.
        clauses.extend(list(c) for c in combinations(ids,len(ids)-2))
    for fn,b in [(CardEnc.atleast,lo),(CardEnc.atmost,hi)]:
        enc = fn(lits=list(range(1,m+1)),bound=b,top_id=top,encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        clauses.extend(enc.clauses)
    with Solver(name="g4",bootstrap_with=clauses) as solver:
        while solver.solve():
            keep = sorted(i for i in solver.get_model() if 1<=i<=m)
            solver.add_clause([-i for i in keep])
            H = nx.Graph()
            H.add_nodes_from(range(n))
            H.add_edges_from(E[i-1] for i in keep)
            if not nx.is_biconnected(H):
                continue
            mask = sum(1<<(i-1) for i in keep)
            assert all(s & mask for s in raw)
            assert set(q for s in raw if (q:=s & mask).bit_count()==1) == {
                1<<(i-1) for i in keep}
            yield H

start = monotonic()
_,emb = nx.check_planarity(nx.complete_graph(4))
R = tuple(tuple(emb.neighbors_cw_order(v)) for v in range(4))
assert len(list(edgecritical(R,1,6,6)))==1
layer = [R]
for n,expected in [(5,1),(6,2),(7,5),(8,14),(9,50),(10,233),(11,1249),(12,7595)]:
    distinct = {}
    for R in layer:
        for V in expand(R):
            k = code(V)
            if k not in distinct:
                distinct[k] = V
    assert len(distinct)==expected
    layer = [v for k,v in sorted(distinct.items())]
    print("triangulations",n,len(layer),"elapsed",round(monotonic()-start,1),flush=True)

# The d=2 case needs no large-root enumeration. A candidate must have
# at most two odd faces by the face-length bound. With two odd faces,
# every dual cut separating them is an odd primal Eulerian subgraph,
# hence has >=2k+3 edges. Route 2k+3 edge-disjoint dual paths from
# one to the other, orient them coherently and orient the Eulerian
# remainder. The primal edge increments +/-1 integrate modulo 2k+3,
# giving a homomorphism to C_(2k+3). Zero odd faces means bipartite.
# At n=12 the only remaining range is alpha=4,d=4,m=22 or 23.
models = Counter()
found = []
done = 0
for R in layer:
    for H in edgecritical(R,4,22,23):
        models[H.number_of_edges()] += 1
        if not any(nx.is_isomorphic(H,J) for J in found):
            found.append(H)
            print("root",len(found),sorted(tuple(sorted(e)) for e in H.edges()),flush=True)
    done += 1
    if done%500==0:
        print("tested",done,"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>272:
        break
print("order 12 sorted canonical triangulation indices [0,%d) of %d;"%(done,len(layer)),
      "models by edge count",sorted(models.items()),"nonisomorphic roots",len(found),flush=True)
```
