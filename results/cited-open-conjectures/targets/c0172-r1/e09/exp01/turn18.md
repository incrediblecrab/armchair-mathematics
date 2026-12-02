```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
import networkx as nx

# Move the order bound for dense clusters: enumerate every connected planar
# 8-vertex H with at most three selected exterior spokes in total.
K = 8
start = monotonic()

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def canonical(A):
    def split(cells):
        while True:
            new = []
            for t in cells:
                g = {}
                for v in bits(t):
                    key = tuple((A[v]&q).bit_count() for q in cells)
                    g[key] = g.get(key,0)|(1<<v)
                new.extend(g[k] for k in sorted(g))
            if len(new)==len(cells):
                break
            cells = new
        if len(cells)==K:
            order = [t.bit_length()-1 for t in cells]
            return sum(((A[a]>>b)&1)<<i for i,(a,b) in enumerate(combinations(order,2)))
        q = min((t.bit_count(),i,t) for i,t in enumerate(cells) if t&(t-1))
        _,i,t = q
        ans,used = [],[]
        for v in bits(t):
            if any(not (A[v]^A[u]) & ~((1<<v)|(1<<u)) for u in used):
                continue
            used.append(v)
            ans.append(split(cells[:i]+[1<<v,t^(1<<v)]+cells[i+1:]))
        return min(ans)
    return split([(1<<K)-1])

def edge(a,b):
    return min(a,b),max(a,b)

seen,graphs = set(),[[] for _ in range(4)]
atlas = nx.graph_atlas_g()
for G in atlas:
    if len(G)!=7 or not nx.is_connected(G) or not nx.check_planarity(G)[0]:
        continue
    base = tuple(sum(1<<j for j in G[i]) for i in range(7))
    for tips in range(1,128):
        if G.number_of_edges()+tips.bit_count()>18:
            continue
        A = tuple(t|(((tips>>i)&1)<<7) for i,t in enumerate(base))+(tips,)
        z = sum(max(0,3-t.bit_count()) for t in A)
        if z>3:
            continue
        key = canonical(A)
        if key in seen:
            continue
        seen.add(key)
        E = frozenset((i,j) for i,t in enumerate(A) for j in bits(t) if i<j)
        if nx.check_planarity(nx.Graph(list(E)))[0]:
            graphs[z].append(E)
print("COMPLETE_PLANAR_CORE_CENSUS",list(map(len,graphs)),
      "CENSUS_SECONDS",round(monotonic()-start,1),flush=True)

@lru_cache(None)
def profiles(k):
    if k==0:
        return ((),)
    return tuple(w+(c,) for w in profiles(k-1) for c in range(min(4,max(w,default=-1)+2)))

FULL = (1<<(4**K))-1
def stripe(v,c):
    s = 4**v
    return ((FULL//((1<<(4*s))-1))*((1<<s)-1))<<(c*s)
X = [[stripe(v,c) for c in range(4)] for v in range(K)]
@lru_cache(None)
def row(I,m):
    good = FULL
    for a,b in combinations(range(4),2):
        if not m & ~((1<<a)|(1<<b)):
            fail = FULL
            for u in bits(I):
                fail &= X[u][a]|X[u][b]
            good &= ~fail
    return good

@lru_cache(maxsize=40000)
def table(E):
    n = 1+max(max(e) for e in E)
    A = [0]*n
    for i,j in E:
        A[i] |= 1<<j
        A[j] |= 1<<i
    assert all(t.bit_count()>=3 for t in A[:K]) and all(t&255 for t in A[K:])
    yes,no = [],[]
    for w in profiles(n-K):
        if any(w[i-K]==w[j-K] for i,j in E if i>=K):
            continue
        allow = FULL
        for ns in A[:K]:
            m = 0
            for j in bits(ns>>K):
                m |= 1<<w[j]
            allow &= row(ns&255,m)
            if not allow:
                break
        if allow:
            j = (allow&-allow).bit_length()-1
            c = tuple((j>>(2*v))&3 for v in range(K))+w
            assert all(len({c[u] for u in bits(t)})>=3 for t in A[:K])
            yes.append(w)
        else:
            no.append(w)
    return yes,no

def cyc(w):
    return min(w[i:]+w[:i] for i in range(len(w)))

def norm(F):
    return min(tuple(sorted(cyc(f) for f in F)),tuple(sorted(cyc(f[::-1]) for f in F)))

def edges(F):
    return frozenset(edge(w[i-1],v) for w in F for i,v in enumerate(w))

def embeddings(E):
    A = {}
    for u,v in E:
        A.setdefault(u,set()).add(v)
        A.setdefault(v,set()).add(u)
    V = set(A)
    a,b = max(E,key=lambda e:(sum(len(A[v]) for v in e),e))
    old,maps = {a,b},{((a,b),)}
    while old!=V:
        v = max(V-old,key=lambda u:(len(A[u]&old),len(A[u]),-u))
        ns = sorted(A[v]&old)
        assert ns
        nxt = set()
        for F in maps:
            for i,f in enumerate(F):
                if not set(ns)<=set(f):
                    continue
                for pos in product(*(tuple(j for j,w in enumerate(f) if u==w) for u in ns)):
                    t = sorted(pos)
                    new = tuple((v,)+(f+f)[a:b+1] for a,b in zip(t,t[1:]+[t[0]+len(f)]))
                    nxt.add(norm(F[:i]+F[i+1:]+new))
        maps,old = nxt,old|{v}
    roots = set()
    for F in maps:
        assert edges(F)==E and len(V)-len(E)+len(F)==2
        for i,r in enumerate(F):
            if min(r)<K:
                fs = F[:i]+F[i+1:]
                roots.add(min((r,fs),(cyc(r[::-1]),tuple(sorted(cyc(f[::-1]) for f in fs)))))
    return sorted(roots)

def certificate(r,F,E):
    yes,no = table(E)
    if not no:
        return "all"
    if not yes:
        return None
    if all(len(set(w))==4 for w in no):
        return "hub"
    if any(all(w[i]==w[j] for w in no) for i,j in combinations(range(len(no[0])),2)):
        return "one_edge"
    fs = [tuple(v-K for v in f if v>=K) for f in (r,)+F]
    assert all(len(f)==len(set(f)) for f in fs)
    small = {pair for f in fs if len(f)<=3 for pair in combinations(sorted(f),2)}
    large = [f for f in fs if len(f)>3]
    feasible = [w for w in yes if all(w[i]!=w[j] for i,j in small)]
    if not feasible:
        return None
    if not large:
        return "separate_faces"
    if len(large)==1:
        f = large[0]
        def canon(w):
            d = {}
            return tuple(d.setdefault(v,len(d)) for v in w)
        proj = {canon(w[i] for i in f) for w in feasible}
        target = {w for w in profiles(len(f)) if all(w[i-1]!=c for i,c in enumerate(w))}
        wheel = {w for w in target if len(set(w))<=3}
        if wheel<=proj:
            return "wheel"
        for i in range(len(f)):
            if {w for w in target if all(w[j]!=w[i] for j in range(len(f)) if j!=i)}<=proj:
                return "fan"
    return None

def children(f,i,E,n):
    t = f[i:]+f[:i]
    u,v = t[:2]
    for j in range(2,len(f)):
        w = t[j]
        if w in (u,v):
            continue
        residual = []
        for arc in (t[1:j+1],t[j:]+(u,)):
            if len(arc)==2:
                continue
            a,b = arc[0],arc[-1]
            if edge(a,b) in E or max(a,b)<K:
                break
            residual.append(cyc(arc))
        else:
            yield (cyc((u,v,w)),*residual)
    yield (cyc((u,v,n)),cyc((u,n)+t[1:]))

def refine(r,F,depth,memo):
    key = r,F,depth
    if key in memo:
        return memo[key]
    E = edges((r,)+F)
    c = certificate(r,F,E)
    if c or not depth:
        memo[key] = c
        return c
    n = 1+max(max(e) for e in E)
    opts = []
    for j,f in enumerate(F):
        if len(f)>3:
            for i,u in enumerate(f):
                v = f[(i+1)%len(f)]
                if min(u,v)<K:
                    kids = set(tuple(sorted(F[:j]+F[j+1:]+new)) for new in children(f,i,E,n))
                    opts.append((int(max(u,v)>=K),len(kids),j,i,kids))
    for *_,kids in sorted(opts,key=lambda z:z[:-1]):
        if all(refine(r,C,depth-1,memo) for C in kids):
            memo[key] = "forced_triangle"
            return memo[key]
    memo[key] = None
    return None

tot = Counter()
for z,group in enumerate(graphs):
    st = Counter()
    residual = []
    for H in group:
        owners = tuple(v for v in range(K) for _ in range(max(0,3-sum(v in e for e in H))))
        assert len(owners)==z
        base = H|frozenset((v,K+i) for i,v in enumerate(owners))
        yes,no = table(base)
        st["tested_cores"] += 1
        if not any(all(w[i]!=w[j] or a!=b for (i,a),(j,b) in combinations(enumerate(owners),2)) for w in no):
            st["arbitrary_admissible_labels"] += 1
            continue
        pending = []
        distinct = set()
        for t in profiles(z):
            if len(set(zip(owners,t)))<len(t):
                continue
            sets = sorted(tuple(sorted(v for i,v in enumerate(owners) if t[i]==j)) for j in set(t))
            E = H|frozenset((v,K+i) for i,ns in enumerate(sets) for v in ns)
            if E in distinct:
                continue
            distinct.add(E)
            pending.extend(embeddings(E))
        st["rooted_embeddings"] += len(pending)
        for depth in range(3):
            memo = {}
            before = len(pending)
            pending = [(r,F) for r,F in pending if not refine(r,F,depth,memo)]
            st["certified_depth_"+str(depth)] += before-len(pending)
            if not pending:
                break
        if pending:
            residual.append((sorted(H),len(pending),pending[0]))
            st["unsettled_roots"] += len(pending)
        else:
            st["all_embeddings_certified"] += 1
        if monotonic()-start>205:
            break
    tot.update(st)
    print("SPOKES",z,"CENSUS",len(group),"RESULT",dict(st),
          "RESIDUAL_CORES",len(residual),"FIRST_RESIDUAL",residual[:2],flush=True)
    if monotonic()-start>205:
        break
print("TOTAL",dict(tot),"SECONDS",round(monotonic()-start,1))
```
