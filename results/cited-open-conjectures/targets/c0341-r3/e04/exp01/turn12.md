```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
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
            if u>v:
                for w in sets[v] & sets[u]:
                    if w>u and w not in (q[j-1],q[(j+1)%len(q)]):
                        out.append({v,u,w})
    return out

def expand(R,target4):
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
                if not target4 or not separators(V):
                    yield tuple(V)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def card(clauses,top,fn,lits,bound):
    if fn==CardEnc.atmost and bound>=len(lits):
        return top
    enc = fn(lits=lits,bound=bound,top_id=top,encoding=EncType.seqcounter)
    clauses.extend(enc.clauses)
    return max(top,enc.nv)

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
    top = card(clauses,top,CardEnc.atleast,edgevars,lo)
    top = card(clauses,top,CardEnc.atmost,edgevars,hi)
    top = card(clauses,top,CardEnc.atmost,tvars,triangle_cap)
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

prior = [
"03 06 08 09 19 1b 1c 1d 27 28 2a 2b 34 37 3a 45 46 4d 56 59 5d 69 78 7a 8b ac bc cd",
"03 08 0b 0c 12 14 19 1d 27 28 2a 37 3a 3d 45 4b 4d 56 59 5b 69 6b 6c 78 7a 8c 9c ad",
"01 03 04 06 08 12 19 1b 1d 27 28 2b 37 38 3a 45 46 4c 56 59 5d 69 78 7b 9d ab ac cd",
"04 06 09 0a 0c 13 15 1b 1d 28 29 2b 34 37 3b 45 46 4c 56 5d 6d 78 7a 7c 89 8a 9d ac",
"06 08 0a 0c 12 14 19 1a 27 28 2d 37 3b 3c 3d 45 49 4d 56 59 5b 6a 6b 78 7d 8c 9a bc"]
found = [nx.Graph([(int(t[0],16),int(t[1],16)) for t in s.split()]) for s in prior]
assert all(len(G)==14 and G.number_of_edges()==28 for G in found)
assert not any(nx.is_isomorphic(G,H) for G,H in combinations(found,2))
_,emb = nx.check_planarity(nx.complete_graph(4))
layer = [tuple(tuple(emb.neighbors_cw_order(v)) for v in range(4))]
for n,expected in [(5,1),(6,2),(7,5),(8,14),(9,50),(10,233),(11,1249),
                   (12,7595),(13,49566),(14,1357)]:
    distinct = {}
    for R in layer:
        for V in expand(R,n==14):
            distinct.setdefault(canonical(V),V)
    assert len(distinct)==expected
    layer = [v for k,v in sorted(distinct.items())]
models = Counter()
for R in layer[837:]:
    for a,lo,hi in [(4,28,29),(5,24,27)]:
        for G in roots(R,a,lo,hi,2*(14-2*a)-2):
            models[a,G.number_of_edges()] += 1
            if not any(nx.is_isomorphic(G,H) for H in found):
                found.append(G)
                print("new root",len(found),sorted(tuple(sorted(e)) for e in G.edges()),flush=True)
print("remaining 520 hosts complete; extra models",sorted(models.items()),
      "distinct roots for all 1357 hosts",len(found),flush=True)

def optimize(G,j):
    E = sorted(tuple(sorted(e)) for e in G.edges())
    ei = {e:i for i,e in enumerate(E)}
    n,m = len(G),len(E)
    masks = [(1<<u)|(1<<v) for u,v in E]
    a = max(s.bit_count() for s in range(1<<n) if all((s&p)!=p for p in masks))
    d = n-2*a
    _,emb = nx.check_planarity(G)
    seen = set()
    F = [len(emb.traverse_face(u,v,seen)) for u in G for v in G[u] if (u,v) not in seen]
    o = sum(v%2 for v in F)
    assert len(F)==m-n+2
    tau,s0 = min((sum((s&p).bit_count()!=1 for p in masks),s) for s in range(1<<(n-1)))
    add = [i for i,p in enumerate(masks) if (s0&p).bit_count()!=1]

    # At k=2 every cycle inequality is dominated by x_e<=2 truncation.
    # Only three- and five-edge simple cycles have positive demand.
    cycles = []
    def walk(path):
        u = path[-1]
        for v in G[u]:
            if v==path[0] and len(path) in (3,5) and path[1]<u:
                cycles.append([ei[tuple(sorted(e))] for e in zip(path,path[1:]+[v])])
            elif v>path[0] and v not in path and len(path)<5:
                walk(path+[v])
    for v in G:
        walk([v])
    clauses = [[-(2*i+2),2*i+1] for i in range(m)]
    top = 2*m
    for C in cycles:
        vs = [2*i+h for i in C for h in (1,2)]
        top = card(clauses,top,CardEnc.atleast,vs,(7-len(C))//2)
    face_lb = (4*len(F)+3*o-2*m+3)//4
    Xlb = max(0,face_lb,(7*tau-m+1)//2)
    for X in range(Xlb,2*m+1):
        extra = []
        card(extra,top,CardEnc.atmost,list(range(1,2*m+1)),X)
        with Solver(name="g4",bootstrap_with=clauses+extra) as solver:
            if solver.solve():
                pos = set(i for i in solver.get_model() if i>0)
                x = [int(2*i+1 in pos)+int(2*i+2 in pos) for i in range(m)]
                break
    assert sum(x)==X
    assert all(len(C)+2*sum(x[i] for i in C)>=7 for C in cycles)
    # Independent parity-double-cover check of the optimized odd girth.
    H = nx.Graph()
    for i,(u,v) in enumerate(E):
        for p in (0,1):
            H.add_edge((u,p),(v,p^1),weight=1+2*x[i])
    og = min(nx.shortest_path_length(H,(v,0),(v,1),weight="weight") for v in G)
    assert og>=7
    # Lower bounds for every k grow affinely; adding two on each member
    # of a minimum disagreement set per increment of k is an explicit
    # upper bound. When slopes and intercepts agree this solves all k.
    exact_face_family = o==2*tau and X==face_lb
    exact_tjoin_family = X==(7*tau-m+1)//2
    print("root",j,"alpha,d,tau,odd_faces",a,d,tau,o,"short cycle counts",
          sorted(Counter(map(len,cycles)).items()),"X lower/opt",Xlb,X,
          "odd girth",og,"W,A,2W-5A",n+2*X,a+X,2*d-a-X,
          "all-k optimum X(k)=X(2)+(k-2)*tau certified",
          exact_face_family or exact_tjoin_family,flush=True)
    if j==1 or 2*d-a-X>=0:
        print("explicit edge order",E,"x(2)",x,"increment indices",add,flush=True)

for j,G in enumerate(found,1):
    optimize(G,j)
```
