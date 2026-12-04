```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import heapq, time, hashlib
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

# Self-contained: no files from earlier runs are needed.
start = time.monotonic()
P = tuple(tuple(map(int,s)) for s in ("0011","0012","0110","0112","0120","0122","0123"))
def canon(t):
    d = {}
    return tuple(d.setdefault(v,len(d)) for v in t)
def action(idx):
    p = [P.index(canon(tuple(q[i] for i in idx))) for q in P]
    return [sum(1 << p[j] for j in range(7) if m >> j & 1) for m in range(128)]
REV = action((1,0,3,2))
MATE = action((2,3,0,1))
REST = P.index((0,1,1,0))

def census(n):
    a = [0]*n
    seen,graphs = set(),[]
    def record():
        code = tuple(a)
        if code in seen:
            return
        E = tuple((i,j) for i,j in combinations(range(n),2) if a[i] >> j & 1)
        graphs.append(E)
        adj = [[j for j in range(n) if a[i] >> j & 1] for i in range(n)]
        def label(q,used,i):
            if i == n:
                inv = [0]*n
                for j,v in enumerate(q):
                    inv[v] = 1 << j
                seen.add(tuple(sum(inv[w] for w in adj[v]) for v in q))
                return
            fresh = tuple(w for w in adj[q[i]] if not (used >> w & 1))
            nxt = used | sum(1 << w for w in fresh)
            for s in permutations(fresh):
                label(q+s,nxt,i+1)
        for v in range(n):
            label((v,),1 << v,0)
        assert code in seen
    def visit(i,k):
        if i == n:
            record()
            return
        if i == k:
            return
        d = 3-a[i].bit_count()
        avail = [j for j in range(i+1,k) if a[j].bit_count()<3]
        for old in range(max(0,d-(n-k)),min(d,len(avail))+1):
            end = k+d-old
            for s in combinations(avail,old):
                js = s+tuple(range(k,end))
                bits = sum(1 << j for j in js)
                a[i] ^= bits
                for j in js: a[j] ^= 1 << i
                visit(i+1,end)
                for j in js: a[j] ^= 1 << i
                a[i] ^= bits
    visit(0,1)
    return graphs

@lru_cache(None)
def autos(n,E):
    G = nx.Graph(E)
    ei = {e:i for i,e in enumerate(E)}
    return tuple(tuple(ei[tuple(sorted((p[u],p[v])))] for u,v in E)
                 for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
def cuts(n,E,k):
    seen = set()
    for c in combinations(range(len(E)),k):
        if c in seen:
            continue
        orb = {tuple(sorted(p[i] for i in c)) for p in autos(n,E)}
        seen.update(orb)
        yield c,len(orb)

class Problem:
    def __init__(self,n,E,cut):
        N = n+2*len(cut)
        eq = {p:i for i,p in enumerate(combinations(range(N),2),1)}
        used = set()
        def lit(i,j):
            key = (i,j) if i<j else (j,i)
            used.add(key)
            return eq[key]
        cls, st = [], []
        nb = [[] for _ in range(n)]
        for e,(a,b) in enumerate(E):
            if e not in cut:
                nb[a].append(b)
                nb[b].append(a)
                cls.append([-lit(a,b)])
            else:
                j = cut.index(e)
                x = n+2*j
                nb[a].append(x)
                nb[b].append(x+1)
                cls.extend(([-lit(a,x)],[-lit(b,x+1)]))
        for a,b,c in nb:
            q = (lit(a,b),lit(a,c),lit(b,c))
            cls.append(q)
            cls.extend((-x,-y) for x,y in combinations(q,2))
        top = len(eq)
        for j,e in enumerate(cut):
            t = (*E[e],n+2*j,n+2*j+1)
            ids = []
            for p in P:
                top += 1
                ids.append(top)
                for a,b in combinations(range(4),2):
                    z = lit(t[a],t[b])
                    cls.append((-top,z if p[a]==p[b] else -z))
            st.append(ids)
        self.st = st
        self.four = Minisat22(bootstrap_with=cls)
        def col(i,k): return top+4*i+k+1
        for i in range(N):
            q = [col(i,k) for k in range(4)]
            self.four.add_clause(q)
            for x,y in combinations(q,2):
                self.four.add_clause((-x,-y))
        for i,j in used:
            z = eq[i,j]
            for k in range(4):
                x,y = col(i,k),col(j,k)
                self.four.add_clause((-x,-y,z))
                self.four.add_clause((-z,-x,y))
        self.four.add_clause([col(0,0)])
        self.cls, self.eq, self.N = cls,eq,N
    def tables(self):
        shape = (7,)*len(self.st)
        f = np.zeros(shape,np.uint8)
        u = np.zeros(shape,np.uint8)
        su = None
        try:
            for i,a in enumerate(product(*self.st)):
                if self.four.solve(assumptions=a):
                    f.flat[i] = u.flat[i] = 1
                    continue
                if su is None:
                    su = Minisat22(bootstrap_with=self.cls)
                    for x,y,z in combinations(range(self.N),3):
                        h,j,k = self.eq[x,y],self.eq[x,z],self.eq[y,z]
                        su.add_clause((-h,-j,k))
                        su.add_clause((-h,j,-k))
                        su.add_clause((h,-j,-k))
                if su.solve(assumptions=a):
                    u.flat[i] = 1
        finally:
            self.four.delete()
            if su is not None: su.delete()
        return f,u

bases = {n:census(n) for n in (4,6,8,10,12)}
assert list(map(len,bases.values())) == [1,2,5,19,85]
bases[14] = [tuple(sorted({tuple(sorted(e)) for i in range(7)
                           for e in ((i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7))}))]
weight = np.array([1<<j for j in range(7)],np.uint8)
def rootmask(t,r):
    return np.tensordot(weight,t,axes=(0,r)).astype(np.uint8)
seededge, seed, seedcount = {}, {}, Counter()
for n,G in bases.items():
    for g,E in enumerate(G):
        for (e,),mult in cuts(n,E,1):
            a,b = (int(rootmask(t,0)) for t in Problem(n,E,(e,)).tables())
            for p in autos(n,E):
                seededge[n,g,p[e]] = (a,b) # orientation corrected separately below
            for rev,(f,u) in enumerate(((a,b),(REV[a],REV[b]))):
                seed.setdefault((f,u),(n,g,e,rev))
                seedcount[f,u] += mult
assert len(seed)==10 and sum(seedcount.values())==3840
print("SEEDS",sorted(seedcount.items()),flush=True)

# Each operator maps input states to a bit mask of possible output states.
# Sorted by n, so dropping identical operators preserves smallest constructions.
ops = {1:{},2:{}}
stats = {k:Counter() for k in (2,3)}
for n in (4,6,8,10):
    for g,E in enumerate(bases[n]):
        for k in (2,3):
            for cut,mult in cuts(n,E,k):
                F,U = Problem(n,E,cut).tables()
                s = stats[k]
                s["orbits"] += 1
                s["placements"] += mult
                s["four_states"] += int(F.sum())
                s["unrestricted_states"] += int(U.sum())
                s["differ"] += not np.array_equal(F,U)
                for r,e in enumerate(cut):
                    A,B = (rootmask(t,r) for t in (F,U))
                    m = (REST,)*(k-1)
                    marginal = int(A[m]),int(B[m])
                    a,b = seededge[n,g,e]
                    assert marginal in ((a,b),(REV[a],REV[b]))
                    inputs = cut[:r]+cut[r+1:]
                    ops[k-1].setdefault((A.tobytes(),B.tobytes()),(n,g,e,inputs))
        print("TEMPLATE",n,g,"operators",len(ops[1]),len(ops[2]),"sec",
              round(time.monotonic()-start,1),flush=True)
print("CUT_STATS",{k:dict(v) for k,v in stats.items()},flush=True)

data, recipe = {},{}
for arity,h in ops.items():
    recipe[arity] = list(h.values())
    data[arity] = tuple(np.stack([np.frombuffer(t[j],dtype=np.uint8).reshape((7,)*arity)
                                 for t in h]) for j in (0,1))
    assert [r[0] for r in recipe[arity]] == sorted(r[0] for r in recipe[arity])

@lru_cache(None)
def reduce_right(arity,side,mask):
    t = data[arity][side]
    ix = [i for i in range(7) if MATE[mask]>>i & 1]
    return np.bitwise_or.reduce(t[...,ix],axis=-1,initial=0)
@lru_cache(None)
def transitions(children):
    arity = len(children)
    out = []
    for side in (0,1):
        a = reduce_right(arity,side,children[-1][side])
        if arity==2:
            ix = [i for i in range(7) if MATE[children[0][side]]>>i & 1]
            a = np.bitwise_or.reduce(a[:,ix],axis=1,initial=0)
        out.append(a)
    codes,first = np.unique(out[0].astype(np.int32)*128+out[1],return_index=True)
    return tuple((divmod(int(code),128),recipe[arity][i]) for code,i in zip(codes,first))

dist,how,heap,done = {},{ },[],{}
def offer(k,n,path):
    if n < dist.get(k,float('inf')):
        dist[k],how[k] = n,path
        heapq.heappush(heap,(n,k))
for k,(n,g,e,rev) in seed.items():
    offer(k,n,(n,g,e,(),(),rev))
def extend(children):
    d = sum(done[k] for k in children)
    for (f,u),(n,g,e,inputs) in transitions(children):
        assert not f & ~u
        for rev,k in enumerate(((f,u),(REV[f],REV[u]))):
            offer(k,d+n,(n,g,e,inputs,children,rev))
hit = None
while heap:
    d,k = heapq.heappop(heap)
    if k in done: continue
    assert d==dist[k]
    done[k]=d
    if k[1] >> REST & 1 and not k[0] >> REST & 1:
        hit=k
        break
    extend((k,))
    for h in done:
        extend((k,h))
        if h!=k: extend((h,k))
print("RESULT", "HIT" if hit else "SATURATED", "pairs",len(done),"hit",hit,
      "sec",round(time.monotonic()-start,2),flush=True)
print("EXACT_MINIMA (four, unrestricted, order)",sorted((f,u,d) for (f,u),d in done.items()))
if hit:
    def expand(k):
        n,g,e,inputs,children,rev = how[k]
        E = bases[n][g]
        p,q = E[e]
        G = nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from(x for i,x in enumerate(E) if i!=e and i not in inputs)
        N = n
        for j,h in zip(inputs,children):
            H,s,t = expand(h)
            G.add_edges_from((x+N,y+N) for x,y in H.edges())
            a,b = E[j]
            G.add_edges_from(((a,N+s),(b,N+t)))
            N += len(H)
        assert len(G)==dist[k]
        return (G,q,p) if rev else (G,p,q)
    G,p,q = expand(hit)
    G.add_edge(p,q)
    assert all(G.degree(v)==3 for v in G)
    print("CLOSED_ADJACENCY", [sorted(G[v]) for v in range(len(G))],flush=True)
```
