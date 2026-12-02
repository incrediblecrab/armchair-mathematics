```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
import networkx as nx

# All 39 residual seven-vertex tip topologies, grouped by the displayed
# graph. Every completion keeps the private induced graph unchanged.
residual = {
    409: [(((0,), (0,3,4,5), (3,)),16), (((0,3), (0,3,4,5)),4)],
    551: [(((0,1,2,3,4,5),),8)],
    569: [(((1,3,4,6),),2)],
    716: [(((1,), (3,)),2), (((1,3),),1)],
    781: [(((6,), (6,)),1)],
    848: [(((1,), (5,)),2), (((1,5),),1)],
    878: [((),1)],
    1002: [((),1)],
}
K = 7
def edge(u,v):
    return min(u,v),max(u,v)

def cyc(w):
    return min(w[i:]+w[:i] for i in range(len(w)))

def norm(F):
    return min(tuple(sorted(cyc(f) for f in F)),
               tuple(sorted(cyc(f[::-1]) for f in F)))

def edges(F):
    return frozenset(edge(w[i-1],v) for w in F for i,v in enumerate(w))

def embeddings(E):
    V = {v for e in E for v in e}
    a,b = max(E,key=lambda e:sum(sum(v in ab for ab in E) for v in e))
    old = {a,b}
    maps = {((a,b),)}
    while old!=V:
        v = max(V-old,key=lambda v:(sum(edge(v,u) in E for u in old),
                                     sum(v in e for e in E),-v))
        ns = sorted(u for u in old if edge(u,v) in E)
        assert ns
        nxt = set()
        for F in maps:
            for fi,f in enumerate(F):
                if not set(ns)<=set(f):
                    continue
                for pos in product(*(tuple(i for i,w in enumerate(f) if w==u) for u in ns)):
                    t = sorted(pos)
                    new = []
                    for i,j in zip(t,t[1:]+[t[0]+len(f)]):
                        new.append((v,)+(f+f)[i:j+1])
                    nxt.add(norm(F[:fi]+F[fi+1:]+tuple(new)))
        old.add(v)
        maps = nxt
    rooted = set()
    for F in maps:
        assert edges(F)==E and len(V)-len(E)+len(F)==2
        for i,r in enumerate(F):
            if min(r)>=K:
                continue
            fs = F[:i]+F[i+1:]
            rooted.add(min((r,fs),(cyc(r[::-1]),tuple(sorted(cyc(f[::-1]) for f in fs)))))
    return sorted(rooted)

@lru_cache(None)
def words(k):
    if not k:
        return ((),)
    return tuple(w+(i,) for w in words(k-1) for i in range(min(4,max(w,default=-1)+2)))

def canon(w):
    d = {}
    return tuple(d.setdefault(v,len(d)) for v in w)

# Bit j denotes private coloring c(v) = (j // 4**v) mod 4.
FULL = (1<<(4**K))-1
def stripe(v,c):
    s = 4**v
    return ((FULL//((1<<(4*s))-1))*((1<<s)-1))<<(c*s)
X = [[stripe(v,c) for c in range(4)] for v in range(K)]

@lru_cache(None)
def row(ns,C):
    good = FULL
    for a,b in combinations(range(4),2):
        if C & ~((1<<a)|(1<<b)):
            continue
        fail = FULL
        for v in ns:
            fail &= X[v][a]|X[v][b]
        good &= ~fail
    return good

@lru_cache(None)
def table(E):
    n = 1+max(max(e) for e in E)
    A = [tuple(u for u in range(n) if edge(v,u) in E) for v in range(n)]
    assert all(len(ns)>=3 for ns in A[:K])
    assert all(any(v<K for v in ns) for ns in A[K:])
    I = [tuple(v for v in ns if v<K) for ns in A[:K]]
    O = [tuple(v-K for v in ns if v>=K) for ns in A[:K]]
    P = [(a-K,b-K) for a,b in E if a>=K]
    yes,no = [],[]
    for w in words(n-K):
        if any(w[a]==w[b] for a,b in P):
            continue
        M = FULL
        for ns,ps in zip(I,O):
            m = 0
            for i in ps:
                m |= 1<<w[i]
            M &= row(ns,m)
            if not M:
                break
        if M:
            j = (M&-M).bit_length()-1
            c = tuple((j//(4**v))%4 for v in range(K))+w
            assert all(len({c[u] for u in ns})>=3 for ns in A[:K])
            yes.append(w)
        else:
            no.append(w)
    return yes,no

@lru_cache(None)
def dissections(a,b):
    if a+1==b:
        return ((),)
    return tuple((f,)+sum(sub,())
        for s in range(1,b-a) for mid in combinations(range(a+1,b),s)
        for f in [(a,*mid,b)]
        for sub in product(*(dissections(i,j) for i,j in zip(f,f[1:]))))

@lru_cache(None)
def langs(k):
    W = [w for w in words(k) if all(w[i-1]!=c for i,c in enumerate(w))]
    caps = []
    for d in dissections(0,k-1):
        caps.append(frozenset(w for w in W if all(
            all(w[f[i-1]]!=w[v] for i,v in enumerate(f))
            and len({w[v] for v in f})<=3 for f in d)))
    for p in (2,3):
        for t in combinations(range(k),p):
            L = set()
            for w in W:
                arcs = [(w+w)[i:j+1] for i,j in zip(t,t[1:]+(t[0]+k,))]
                if any(len(set(cs))==p for cs in product(*(set(range(4))-set(a) for a in arcs))):
                    L.add(w)
            caps.append(frozenset(L))
    assert all(caps)
    return tuple(set(caps))

def certificate(r,F,E):
    yes,no = table(E)
    if not no:
        return "all"
    if not yes:
        return None
    if all(len(set(w))==4 for w in no):
        return "hub"
    if any(all(w[i]==w[j] for w in no) for i,j in combinations(range(len(no[0])),2)):
        return "add_one_edge"
    ps = [tuple(v-K for v in f if v>=K) for f in (r,)+F]
    assert all(len(set(p))==len(p) for p in ps)
    small = {e for p in ps if len(p)<=3 for e in combinations(sorted(p),2)}
    large = [p for p in ps if len(p)>3]
    feasible = [w for w in yes if all(w[i]!=w[j] for i,j in small)]
    if not feasible:
        return None
    if not large:
        return "separate_faces"
    if len(large)==1:
        f = large[0]
        proj = {canon(w[i] for i in f) for w in feasible}
        if any(L<=proj for L in langs(len(f))):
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
    key = (r,F,depth)
    if key in memo:
        return memo[key]
    E = edges((r,)+F)
    c = certificate(r,F,E)
    if c or depth==0:
        memo[key] = c
        return c
    n = 1+max(max(e) for e in E)
    opts = []
    for j,f in enumerate(F):
        if len(f)<=3:
            continue
        for i,u in enumerate(f):
            v = f[(i+1)%len(f)]
            if min(u,v)>=K:
                continue
            kids = tuple(sorted(set(tuple(sorted(F[:j]+F[j+1:]+t))
                                    for t in children(f,i,E,n))))
            opts.append((int(max(u,v)>=K),len(kids),j,i,kids))
    for *_,kids in sorted(opts):
        if all(refine(r,C,depth-1,memo) for C in kids):
            memo[key] = "forced_triangle"
            return memo[key]
    memo[key] = None
    return None

# Cross-check the insertion-based embedding generator on the bowtie
# with one common public tip (12 labeled rooted embeddings from turn 13).
bow = frozenset(((0,1),(0,4),(1,4),(2,3),(2,4),(3,4),
                 (0,5),(1,5),(2,5),(3,5)))
assert len(embeddings(bow))==12
atlas = nx.graph_atlas_g()
start = monotonic()
tot = Counter()
for idx,patterns in residual.items():
    for tips,mult in patterns:
        E = frozenset(edge(i,j) for i,j in atlas[idx].edges())|frozenset(
            (v,K+i) for i,ns in enumerate(tips) for v in ns)
        pending = embeddings(E)
        assert pending
        original = len(pending)
        tot["rooted_embeddings"] += original
        outcome = []
        for depth in range(5):
            memo = {}
            pending = [(r,F) for r,F in pending if not refine(r,F,depth,memo)]
            outcome.append((depth,len(pending),dict(Counter(c for c in memo.values() if c))))
            if not pending or monotonic()-start>200:
                break
        tot["certified"] += original-len(pending)
        tot["unsettled"] += len(pending)
        print("ATLAS",idx,"TIPS",tips,"MULT",mult,"ROOTED",original,
              "DEPTH_REMAIN_CERTS",outcome,"FIRST_UNSETTLED",pending[:1],flush=True)
        if monotonic()-start>200:
            break
    if monotonic()-start>200:
        break
print("TOTAL",dict(tot),"PUBLIC_TABLES",table.cache_info(),"SECONDS",round(monotonic()-start,1))
```
