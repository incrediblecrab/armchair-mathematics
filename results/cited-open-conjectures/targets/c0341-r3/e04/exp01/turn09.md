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
    first = min(freq, key=lambda x: (freq[x], x))
    best = None
    for v, q in enumerate(R):
        if sig[v] != first:
            continue
        second = min(sig[u] for u in q)
        for u in q:
            if sig[u] != second:
                continue
            for sign in (1, -1):
                order, anchor, ids = [v], [u], [-1]*len(R)
                ids[v] = 0
                word = bytearray()
                for j, x in enumerate(order):
                    p = R[x]
                    start = p.index(anchor[j])
                    word.append(len(p))
                    for h in range(len(p)):
                        y = p[(start+sign*h) % len(p)]
                        if ids[y] < 0:
                            ids[y] = len(order)
                            order.append(y)
                            anchor.append(x)
                        word.append(ids[y])
                if best is None or word < best:
                    best = word
    return bytes(best)

def expand(R):
    w = len(R)
    for v, row in enumerate(R):
        for j in range(len(row)):
            q = row[j:] + row[:j]
            a = q[0]
            for r in range(min(2, len(q)-2)+1):
                b = q[r+1]
                V = list(R)
                V[v] = (a,w) + q[r+1:]
                V.append(q[:r+2] + (v,))
                for end, after in ((a,0), (b,1)):
                    k = R[end].index(v)+after
                    V[end] = R[end][:k]+(w,)+R[end][k:]
                for u in q[1:r+1]:
                    V[u] = tuple(w if x == v else x for x in R[u])
                yield tuple(V)

def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

class Universe:
    def __init__(self,n,a):
        self.n, self.a = n,a
        U = list(combinations(range(n),a+1))
        self.all = (1<<len(U))-1
        self.member = [sum(1<<j for j,s in enumerate(U) if v in s) for v in range(n)]
        self.pair = {e:self.member[e[0]] & self.member[e[1]]
                     for e in combinations(range(n),2)}
        self.rows = np.array([[u*n+v for u,v in combinations(s,2)] for s in U],
                             dtype=np.int16)

    @lru_cache(maxsize=60000)
    def degree_obstructions(self,v,nbr):
        # If U is private for edge xy, the vertices of U other than x,y
        # need three available neighbors OUTSIDE U, and x,y need two.
        one = two = three = 0
        for u in indices(nbr):
            out = self.all ^ self.member[u]
            three |= two & out
            two |= one & out
            one |= out
        return self.member[v] & ~three, self.member[v] & ~two

def search(R,U,lo,hi,stats):
    n = len(R)
    E = sorted((v,u) for v,q in enumerate(R) for u in q if v<u)
    m = len(E)
    full = (1<<m)-1
    row = [U.pair[e] for e in E]
    stars = [sum(1<<i for i,e in enumerate(E) if v in e) for v in range(n)]
    F,Q = 0,full
    while True:
        if F.bit_count()>hi or Q.bit_count()<lo:
            return []
        for star in stars:
            p = star & Q
            if p.bit_count()<3:
                return []
            if p.bit_count()==3:
                F |= p
        if F & ~Q:
            return []
        cover = multi = fc = fm = 0
        nbr = [0]*n
        for i in indices(Q):
            u,v = E[i]
            nbr[u] |= 1<<v
            nbr[v] |= 1<<u
            b = row[i]
            multi |= cover & b
            cover |= b
            if (F>>i)&1:
                fm |= fc & b
                fc |= b
        if cover != U.all:
            return []
        bad, verybad = zip(*(U.degree_obstructions(v,p) for v,p in enumerate(nbr)))
        forced, allowed = F,Q
        priv = [0]*m
        for i in indices(Q):
            u,v = E[i]
            blocked = verybad[u] | verybad[v] | (fm if (F>>i)&1 else fc)
            for x in range(n):
                if x!=u and x!=v:
                    blocked |= bad[x]
            priv[i] = row[i] & ~blocked
            if not priv[i]:
                allowed ^= 1<<i
            if row[i] & ~multi:
                forced |= 1<<i
        if forced & ~allowed or forced.bit_count()>hi or allowed.bit_count()<lo:
            return []
        if (F,Q)==(forced,allowed):
            break
        F,Q = forced,allowed

    stats["passed private-witness propagation"] += 1
    # Residual SAT: hit every (a+1)-set, with a private witness per kept
    # edge. Each auxiliary stands for the absence of a particular set of
    # competing edges in a private witness.
    lookup = np.zeros(n*n,np.int64)
    for i in indices(Q):
        u,v = E[i]
        lookup[u*n+v] = 1<<i
    M = np.bitwise_or.reduce(lookup[U.rows],axis=1).tolist()
    clauses = [[i+1] for i in indices(F)] + [[-i-1] for i in indices(full^Q)]
    free = Q ^ F
    raw = sorted({s for s in M if not (s&F)},key=int.bit_count)
    retained = [[] for _ in E]
    for s in raw:
        ids = list(indices(s))
        assert ids
        if any((z & s)==z for i in ids for z in retained[i]):
            continue
        retained[ids[0]].append(s)
        clauses.append([i+1 for i in ids])
    top, aux = m, {}
    for i in indices(Q):
        options = {M[j] & free & ~(1<<i) for j in indices(priv[i])}
        if 0 in options:
            continue
        c = [-i-1]
        minimal = []
        for s in sorted(options,key=int.bit_count):
            if any((t & s)==t for t in minimal):
                continue
            minimal.append(s)
            if s.bit_count()==1:
                c.append(-s.bit_length())
            else:
                if s not in aux:
                    top += 1
                    aux[s] = top
                    clauses.extend([[-top,-j-1] for j in indices(s)])
                c.append(aux[s])
        clauses.append(c)
    for star in stars:
        p = list(indices(star & Q))
        clauses.extend([i+1 for i in part] for part in combinations(p,len(p)-2))
    for fn,bound in ((CardEnc.atleast,lo),(CardEnc.atmost,hi)):
        enc = fn(lits=list(range(1,m+1)),bound=bound,top_id=top,
                 encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        clauses.extend(enc.clauses)
    out = []
    with Solver(name="g4",bootstrap_with=clauses) as solver:
        while solver.solve():
            kept = [j-1 for j in solver.get_model() if 1<=j<=m]
            solver.add_clause([-i-1 for i in kept])
            mask = sum(1<<i for i in kept)
            hits = {s & mask for s in M}
            assert 0 not in hits and all((1<<i) in hits for i in kept)
            H = nx.Graph()
            H.add_nodes_from(range(n))
            H.add_edges_from(E[i] for i in kept)
            assert min(dict(H.degree()).values())>=3 and lo<=len(kept)<=hi
            if nx.is_biconnected(H):
                out.append(H)
    return out

start = monotonic()
_,emb = nx.check_planarity(nx.complete_graph(4))
R = tuple(tuple(emb.neighbors_cw_order(v)) for v in range(4))
assert len(search(R,Universe(4,1),6,6,Counter()))==1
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
    print("triangulations",n,len(layer),"elapsed",round(monotonic()-start,1),flush=True)

# These are all root ranges on 13 vertices not excluded by the face
# count, the T-join bound and the d<=2 argument in the preceding run.
cases = [(Universe(13,4),25,26),(Universe(13,5),21,24)]
stats = [Counter() for _ in cases]
models = Counter()
found = []
done = 0
for R in layer:
    for j,(U,lo,hi) in enumerate(cases):
        for H in search(R,U,lo,hi,stats[j]):
            models[U.a,H.number_of_edges()] += 1
            if not any(nx.is_isomorphic(H,J) for J in found):
                found.append(H)
                print("new root: alpha",U.a,"edges",
                      sorted(tuple(sorted(e)) for e in H.edges()),flush=True)
    done += 1
    if done%4000==0:
        print("tested",done,"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>270:
        break
print("order 13 sorted canonical indices [0,%d) of %d"%(done,len(layer)),
      "passed propagation",[(U.a,dict(s)) for (U,_,_),s in zip(cases,stats)],
      "models by (alpha,m)",sorted(models.items()),"distinct roots",len(found),flush=True)
```
