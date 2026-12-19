```python
from collections import Counter, defaultdict
from itertools import combinations
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# Extend the cubic seed census to 16 vertices. Adjacencies are bit masks.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def edges(A):
    return [(v,w) for v,row in enumerate(A) for w in bits(row >> (v+1) << (v+1))]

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

def profiles(A):
    sig = []
    for i in range(len(A)):
        layer = seen = 1<<i
        profile = []
        while layer:
            nxt = internal = 0
            todo = layer
            while todo:
                b = todo & -todo
                row = A[b.bit_length()-1]
                todo ^= b
                nxt |= row
                internal += (row & layer).bit_count()
            profile.append((layer.bit_count(),internal))
            layer = nxt & ~seen
            seen |= layer
        sig.append(tuple(profile))
    return sig

def template(A,sig):
    freq = Counter(sig)
    order = []
    done = 0
    while len(order)<len(A):
        v = max((i for i in range(len(A)) if not done>>i&1),
                key=lambda i:((A[i]&done).bit_count(),-freq[sig[i]]))
        order.append(v)
        done |= 1<<v
    return [(sig[v], tuple(j for j,u in enumerate(order[:i]) if A[v]>>u&1))
            for i,v in enumerate(order)]

def matches(T,A,masks):
    # A vertex bijection preserving all edges is an isomorphism: the two
    # graphs are cubic of the same order, hence have the same edge count.
    image = [0]*len(A)
    def visit(i,used):
        if i==len(A): return True
        sig,back = T[i]
        m = masks[sig] & ~used
        for j in back: m &= A[image[j]]
        while m:
            b = m & -m
            m ^= b
            image[i] = b.bit_length()-1
            if visit(i+1,used|b): return True
        return False
    return visit(0,0)

def census(D,n):
    buckets = defaultdict(list)
    result = []
    for A in expand(D,n):
        sig = profiles(A)
        bucket = buckets[tuple(sorted(sig))]
        masks = defaultdict(int)
        for i,s in enumerate(sig): masks[s] |= 1<<i
        if any(matches(T,A,masks) for T in bucket): continue
        result.append(A)
        bucket.append(template(A,sig))
    return result

def colour(A,k):
    n = len(A)
    def x(v,h): return 1+v*k+h
    F = []
    top = n*k
    for v in range(n):
        row = [x(v,h) for h in range(k)]
        F.append(row)
        F.extend([-a,-b] for a,b in combinations(row,2))
        for h in range(1,k):
            F.append([-x(v,h)]+[x(u,h-1) for u in range(v)])
    for a,b in edges(A):
        F.extend([-x(a,h),-x(b,h)] for h in range(k))
    for row in A:
        N = list(bits(row))
        if len(N)!=3: continue
        F.extend([-x(u,h) for u in N] for h in range(k))
        eq = []
        for a,b in combinations(N,2):
            top += 1
            eq.append(top)
            F.extend([-top,-x(a,h),x(b,h)] for h in range(k))
        F.append(eq)
    with Solver(name='g3', bootstrap_with=F) as s:
        if not s.solve(): return None
        M = set(s.get_model())
    c = [next(h for h in range(k) if x(v,h) in M) for v in range(n)]
    assert all(c[a]!=c[b] for a,b in edges(A))
    assert all(len({c[u] for u in bits(row)})==2 for row in A if row.bit_count()==3)
    return c

D = {4:[(14,13,11,7)]}
expected = {6:2,8:5,10:19,12:85,14:509,16:4060}
for n,number in expected.items():
    t = monotonic()
    D[n] = census(D,n)
    assert len(D[n])==number,(n,len(D[n]),number)
    print("order",n,"nonisomorphic seeds",number,"seconds",round(monotonic()-t,1),flush=True)

rejected = []
for A in D[16]:
    if colour(A,4) is not None: continue
    c = colour(A,16)
    G = nx.Graph()
    G.add_nodes_from(range(16))
    G.add_edges_from(edges(A))
    seed = nx.to_graph6_bytes(G,header=False).strip().decode()
    if c is not None:
        print("GAP",repr(seed),"edges",edges(A),"colouring",c,flush=True)
        break
    rejected.append(seed)
else:
    print("order 16: four-SAT",4060-len(rejected),"unrestricted-UNSAT",len(rejected))
print("unrestricted-UNSAT seeds, graph6:",repr(rejected))
```
