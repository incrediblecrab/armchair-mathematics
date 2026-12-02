```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
import networkx as nx

K = 8
start = monotonic()

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def edge(u,v):
    return min(u,v),max(u,v)

def canonical(A):
    def rec(cells):
        while True:
            out = []
            for t in cells:
                g = {}
                for v in bits(t):
                    key = tuple((A[v]&q).bit_count() for q in cells)
                    g[key] = g.get(key,0)|(1<<v)
                out.extend(g[k] for k in sorted(g))
            if len(out)==len(cells):
                break
            cells = out
        if len(cells)==K:
            order = [q.bit_length()-1 for q in cells]
            return sum(((A[u]>>v)&1)<<i for i,(u,v) in enumerate(combinations(order,2)))
        _,i,t = min((q.bit_count(),i,q) for i,q in enumerate(cells) if q&(q-1))
        ans,used = [],[]
        for v in bits(t):
            if any(not (A[v]^A[u])&~((1<<v)|(1<<u)) for u in used):
                continue
            used.append(v)
            ans.append(rec(cells[:i]+[1<<v,t^(1<<v)]+cells[i+1:]))
        return min(ans)
    return rec([255])

graphs,seen = [],set()
for G in nx.graph_atlas_g():
    if len(G)!=7 or not nx.is_connected(G) or not nx.check_planarity(G)[0]:
        continue
    base = tuple(sum(1<<j for j in G[i]) for i in range(7))
    for t in range(1,128):
        if G.number_of_edges()+t.bit_count()>18:
            continue
        A = tuple(a|(((t>>i)&1)<<7) for i,a in enumerate(base))+(t,)
        key = canonical(A)
        if key in seen:
            continue
        seen.add(key)
        E = frozenset((i,j) for i,a in enumerate(A) for j in bits(a) if i<j)
        if nx.check_planarity(nx.Graph(list(E)))[0]:
            graphs.append((A,E))
print("ALL_CONNECTED_PLANAR_ORDER_8",len(graphs),flush=True)

FULL = (1<<(4**K))-1
def stripe(v,c):
    s = 4**v
    return ((FULL//((1<<(4*s))-1))*((1<<s)-1))<<(c*s)
X = [[stripe(v,c) for c in range(4)] for v in range(K)]

@lru_cache(None)
def ok(ns,m):
    t = FULL
    for a,b in combinations(range(4),2):
        if m & ~((1<<a)|(1<<b)):
            continue
        fail = FULL
        for v in bits(ns):
            fail &= X[v][a]|X[v][b]
        t &= ~fail
    return t

@lru_cache(None)
def words(k,ncol):
    if not k:
        return ((),)
    return tuple(w+(i,) for w in words(k-1,ncol)
                 for i in range(min(ncol,max(w,default=-1)+2)))

def private_witness(mask):
    j = (mask&-mask).bit_length()-1
    return tuple((j>>(2*v))&3 for v in range(K))

census,hard = {},{}
for A,E in graphs:
    ports = [v for v,a in enumerate(A) if a.bit_count()<3]
    z = sum(3-A[v].bit_count() for v in ports)
    st = census.setdefault(z,Counter())
    st["cores"] += 1
    fixed = FULL
    for a in A:
        if a.bit_count()>=3:
            fixed &= ok(a,0)
    reject = 0
    for w in words(len(ports),3):
        m = fixed
        exterior = [0]*K
        for v,c in zip(ports,w):
            exterior[v] = 1<<c if A[v].bit_count()==2 else 7^(1<<c)
            m &= ok(A[v],exterior[v])
        if m:
            col = private_witness(m)
            assert all(len({col[u] for u in bits(a)}|set(bits(exterior[v])))>=3
                       for v,a in enumerate(A))
        else:
            reject += 1
    st["three_color_profiles"] += len(words(len(ports),3))
    st["rejected_profiles"] += reject
    st["hub_universal"] += not reject
    if reject:
        hard.setdefault(z,[]).append((A,E))
for z,st in sorted(census.items()):
    print("CENSUS spokes",z,dict(st),flush=True)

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
    while old!=V and maps:
        v = max(V-old,key=lambda u:(len(A[u]&old),len(A[u]),-u))
        ns = sorted(A[v]&old)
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
    return roots

@lru_cache(maxsize=30000)
def table(E):
    n = 1+max(max(e) for e in E)
    A = [0]*n
    for u,v in E:
        A[u] |= 1<<v
        A[v] |= 1<<u
    assert all(t.bit_count()>=3 for t in A[:K]) and all(t&255 for t in A[K:])
    pe = [(u-K,v-K) for u,v in E if u>=K]
    ns = [(a&255,tuple(bits(a>>K))) for a in A[:K]]
    yes,no = [],[]
    for w in words(n-K,4):
        if any(w[i]==w[j] for i,j in pe):
            continue
        m = FULL
        for inn,ps in ns:
            mask = 0
            for i in ps:
                mask |= 1<<w[i]
            m &= ok(inn,mask)
            if not m:
                break
        if m:
            col = private_witness(m)+w
            assert all(len({col[u] for u in bits(a)})>=3 for a in A[:K])
            yes.append(w)
        else:
            no.append(w)
    return yes,no

@lru_cache(maxsize=30000)
def cheap(E):
    yes,no = table(E)
    if not no:
        return "all"
    if all(len(set(w))==4 for w in no):
        return "hub"
    if any(all(w[i]==w[j] for w in no) for i,j in combinations(range(len(no[0])),2)):
        return "one_edge"
    return None

def canon(w):
    d = {}
    return tuple(d.setdefault(v,len(d)) for v in w)

@lru_cache(None)
def ds(a,b):
    if a+1==b:
        return ((),)
    return tuple((f,)+sum(sub,())
        for s in range(1,b-a) for mid in combinations(range(a+1,b),s)
        for f in [(a,*mid,b)]
        for sub in product(*(ds(i,j) for i,j in zip(f,f[1:]))))

@lru_cache(None)
def caps(k):
    W = [w for w in words(k,4) if all(w[i-1]!=c for i,c in enumerate(w))]
    L = set()
    for d in ds(0,k-1):
        L.add(frozenset(w for w in W if all(all(w[f[i-1]]!=w[v] for i,v in enumerate(f))
                                              and len({w[v] for v in f})<=3 for f in d)))
    for p in (2,3):
        for t in combinations(range(k),p):
            good = set()
            for w in W:
                arcs = [(w+w)[i:j+1] for i,j in zip(t,t[1:]+(t[0]+k,))]
                if any(len(set(cs))==p for cs in product(*(set(range(4))-set(a) for a in arcs))):
                    good.add(w)
            L.add(frozenset(good))
    assert all(L)
    return sorted(L,key=len)

def certificate(r,F,E):
    c = cheap(E)
    if c:
        return c
    yes,_ = table(E)
    if not yes:
        return None
    fs = [tuple(v-K for v in f if v>=K) for f in (r,)+F]
    assert all(len(set(f))==len(f) for f in fs)
    small = {ab for f in fs if len(f)<=3 for ab in combinations(sorted(f),2)}
    large = [f for f in fs if len(f)>3]
    possible = [w for w in yes if all(w[i]!=w[j] for i,j in small)]
    if not possible:
        return None
    if not large:
        return "separate_faces"
    if len(large)==1 and len(large[0])<=7:
        f = large[0]
        proj = {canon(w[i] for i in f) for w in possible}
        if any(L<=proj for L in caps(len(f))):
            return "face_cap"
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

for z in sorted(k for k in hard if k>=4):
    st,first = Counter(),None
    for A,H in hard[z]:
        owners = tuple(v for v,a in enumerate(A) for _ in range(max(0,3-a.bit_count())))
        # These are partitions into actual vertex identities, NOT colors.
        if z>8 or monotonic()-start>200:
            break
        distinct = set()
        unresolved = False
        for w in words(z,z):
            if len(set(zip(owners,w)))<z:
                continue
            tips = sorted(tuple(sorted(v for i,v in enumerate(owners) if w[i]==t)) for t in set(w))
            E = H|frozenset((v,K+i) for i,ns in enumerate(tips) for v in ns)
            if E in distinct:
                continue
            distinct.add(E)
            c = cheap(E)
            if c:
                st["tip_graphs_"+c] += 1
                continue
            pending = embeddings(E)
            st["roots"] += len(pending)
            for depth in range(3):
                memo = {}
                before = len(pending)
                pending = [(r,F) for r,F in pending if not refine(r,F,depth,memo)]
                st["roots_certified_depth_"+str(depth)] += before-len(pending)
                if not pending or monotonic()-start>215:
                    break
            if pending:
                unresolved = True
                st["unsettled_roots"] += len(pending)
                if first is None:
                    first = (sorted(H),tips,pending[0])
            if monotonic()-start>215:
                break
        if monotonic()-start>215:
            break
        st["finished_cores"] += 1
        st["certified_cores"] += not unresolved
    print("REFINEMENT spokes",z,"TOTAL_HARD",len(hard[z]),"RESULT",dict(st),
          "FIRST_UNSETTLED_PARTIAL",first,flush=True)
    if z>8 or monotonic()-start>200:
        break

# Explicit independent positive certificate for the smallest rejected pocket word.
F = [(0,1,4),(1,4,5),(1,2,5),(2,5,6),(2,3,6)]
marked = [(0,1,7),(1,2,7),(2,3,7),(3,0,7)]
A = [set() for _ in range(12)]
for f in F+marked:
    for u,v in combinations(f,2):
        A[u].add(v)
        A[v].add(u)
for z,f in enumerate(marked,8):
    A[z].update(f)
    for v in f:
        A[v].add(z)
c = (0,1,0,1,2,2,2,2,3,3,3,3)
seen = [sorted({c[u] for u in ns}) for ns in A]
assert all(len(s)>=min(3,len(ns)) for s,ns in zip(seen,A))
print("POCKET_CONTROL",c,"OPEN_NEIGHBOR_COLORS",seen,"SECONDS",round(monotonic()-start,1))
```
