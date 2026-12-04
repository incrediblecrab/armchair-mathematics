```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def edges(A):
    return [(v,w) for v,row in enumerate(A) for w in bits(row & (-2 << v))]

def modify(A,n,remove,add):
    B = list(A) + [0]*(n-len(A))
    for v,w in remove:
        B[v] ^= 1<<w
        B[w] ^= 1<<v
    for v,w in add:
        B[v] |= 1<<w
        B[w] |= 1<<v
    return tuple(B)

def expand(D,n):
    for A in D.get(n-2,()):
        a,b = range(n-2,n)
        for (u,v),(s,t) in combinations(edges(A),2):
            yield modify(A,n,[(u,v),(s,t)],[(u,a),(v,a),(s,b),(t,b),(a,b)])
    for A in D.get(n-4,()):
        a,b,c,d = range(n-4,n)
        for u,v in edges(A):
            yield modify(A,n,[(u,v)],[(u,a),(v,b),(a,c),(a,d),(b,c),(b,d),(c,d)])
    for A in D.get(n-6,()):
        a,b,c,d,p,y = range(n-6,n)
        for u,v in edges(A):
            yield modify(A,n,[(u,v)],[(u,y),(v,y),(y,p),(p,a),(p,b),
                                        (a,c),(a,d),(b,c),(b,d),(c,d)])

def signatures(A):
    result = []
    for i in range(len(A)):
        layer = seen = 1<<i
        s = 0
        while layer:
            nxt = internal = 0
            todo = layer
            while todo:
                b = todo & -todo
                row = A[b.bit_length()-1]
                todo ^= b
                nxt |= row
                internal += (row & layer).bit_count()
            s = (s<<11) | (layer.bit_count()<<6) | internal
            layer = nxt & ~seen
            seen |= layer
        result.append(s)
    return result

def fresh(A,buckets):
    sig = signatures(A)
    bucket = buckets[sum(row.bit_count() for row in A),tuple(sorted(sig))]
    masks = defaultdict(int)
    for i,s in enumerate(sig): masks[s] |= 1<<i
    image = [0]*len(A)
    def matches(T,i,used):
        if i==len(A): return True
        s,back = T[i]
        m = masks[s] & ~used
        for j in back: m &= A[image[j]]
        while m:
            b = m & -m
            m ^= b
            image[i] = b.bit_length()-1
            if matches(T,i+1,used|b): return True
        return False
    if any(matches(T,0,0) for T in bucket): return False
    done = 0
    order = []
    for _ in A:
        v = max(bits(((1<<len(A))-1)^done),
                key=lambda u:((A[u]&done).bit_count(),-masks[sig[u]].bit_count()))
        order.append(v)
        done |= 1<<v
    bucket.append([(sig[v], tuple(j for j,u in enumerate(order[:i]) if A[v]>>u&1))
                   for i,v in enumerate(order)])
    return True

def census(D,n):
    buckets = defaultdict(list)
    for A in expand(D,n):
        if fresh(A,buckets): yield A

@lru_cache(None)
def base(n,k):
    F = []
    for v in range(n):
        row = tuple(1+v*k+h for h in range(k))
        F.append(row)
        F.extend((-a,-b) for a,b in combinations(row,2))
        F.extend((-row[h],)+tuple(u*k+h for u in range(v)) for h in range(1,k))
    return F

@lru_cache(None)
def edgeclauses(a,b,k):
    return [(-1-a*k-h,-1-b*k-h) for h in range(k)]

@lru_cache(12000)
def neighborhood(n,k,v,N):
    F = [tuple(-1-u*k-h for u in N) for h in range(k)]
    eq = []
    for j,(a,b) in enumerate(combinations(N,2)):
        t = 1+n*k+3*v+j
        eq.append(t)
        F.extend((-t,-1-a*k-h,1+b*k+h) for h in range(k))
    F.append(tuple(eq))
    return F

def colour(A,k):
    n = len(A)
    F = base(n,k).copy()
    E = edges(A)
    for a,b in E: F.extend(edgeclauses(a,b,k))
    for v,row in enumerate(A):
        if row.bit_count()==3:
            F.extend(neighborhood(n,k,v,tuple(bits(row))))
    with Solver(name='g3',bootstrap_with=F) as s:
        if not s.solve(): return None
        M = s.get_model()
    c = [next(h for h in range(k) if M[v*k+h]>0) for v in range(n)]
    assert all(c[a]!=c[b] for a,b in E)
    assert all(len({c[u] for u in bits(row)})==2 for row in A if row.bit_count()==3)
    return c

def graph(A):
    G = nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from(edges(A))
    return G

def adj(G):
    V = sorted(G)
    ix = {v:i for i,v in enumerate(V)}
    return tuple(sum(1<<ix[u] for u in G[v]) for v in V)

def g6(G):
    return nx.to_graph6_bytes(G,header=False).strip().decode()

class Gap(Exception): pass

def impossible(A,four_rejected=False):
    if not four_rejected and colour(A,4) is not None: return False
    c = colour(A,len(A))
    if c is None: return True
    G = graph(A)
    for S in nx.connected_components(G):
        B = adj(G.subgraph(S))
        if colour(B,4) is None:
            raise Gap(edges(B), [c[v] for v in sorted(S)])
    raise AssertionError("all components accepted")

cores = [nx.from_graph6_bytes(b'FFqbG')]
assert impossible(adj(cores[0]))

def obstruction(A):
    G = graph(A)
    for K in cores:
        if len(K)>len(G) or K.number_of_edges()>G.number_of_edges(): continue
        f = next(nx.isomorphism.GraphMatcher(G,K).subgraph_monomorphisms_iter(),None)
        if f is not None:
            inv = {b:a for a,b in f.items()}
            return g6(K),[(inv[a],inv[b]) for a,b in K.edges]
    J = G.copy()
    for a,b in list(G.edges):
        J.remove_edge(a,b)
        if not impossible(adj(J)): J.add_edge(a,b)
    J.remove_nodes_from(list(nx.isolates(J)))
    assert nx.is_connected(J) and impossible(adj(J))
    cores.append(J)
    print("new edge-minimal obstruction",len(J),J.number_of_edges(),repr(g6(J)),flush=True)
    return g6(J),list(J.edges)

def lattice(A):
    seen = defaultdict(list)
    q = [(A,True)]
    counts = Counter()
    root_core = None
    while q:
        B,isroot = q.pop()
        if not fresh(B,seen): continue
        if not impossible(B,isroot):
            counts['4-SAT'] += 1
            continue
        name,cut = obstruction(B)
        if isroot: root_core = name
        counts['unrestricted-UNSAT'] += 1
        for a,b in cut:
            J = graph(modify(B,len(B),[(a,b)],[]))
            q.extend((adj(J.subgraph(S)),False) for S in nx.connected_components(J))
    return root_core,counts

D = {4:[(14,13,11,7)]}
for n,number in [(6,2),(8,5),(10,19),(12,85),(14,509),(16,4060)]:
    D[n] = list(census(D,n))
    assert len(D[n])==number
print("starting order 18",flush=True)
t = monotonic()
roots = Counter()
root_cores = Counter()
lattice_counts = Counter()
try:
    for i,A in enumerate(census(D,18),1):
        if colour(A,4) is not None:
            roots['4-SAT'] += 1
        else:
            name,counts = lattice(A)
            roots['unrestricted-UNSAT'] += 1
            root_cores[name] += 1
            lattice_counts.update(counts)
        if i%10000==0:
            print("processed",i,"roots",dict(roots),"seconds",round(monotonic()-t,1),flush=True)
    assert i==41301,i
    print("order 18 complete:",dict(roots))
    print("rejected roots by first core:",dict(root_cores))
    print("lattice totals, summed per rejected seed:",dict(lattice_counts))
except Gap as hit:
    print("GAP seed",repr(g6(graph(A))),"core edges and unrestricted colouring",hit.args,flush=True)
```
