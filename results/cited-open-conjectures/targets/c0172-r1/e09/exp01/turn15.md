```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from time import monotonic

# Recheck the four unresolved six-vertex cores using actual selected
# spokes. In particular, try TWO adjacent cap hubs: in cyclic order
# p,q,e,s,t,f, one hub sees f,p,q,e and the other sees e,s,t,f.
cores = {
    "opposite_leaves": ((0,2),(1,3),(2,4),(2,5),(3,4),(3,5)),
    "opposite_leaves_chord": ((0,1),(1,2),(1,4),(1,5),(2,3),(2,4),(2,5)),
    "three_ears": ((0,4),(0,5),(1,2),(1,3),(1,4),(2,3),(2,4),(4,5)),
    "no_selected_tips": ((0,1),(0,2),(0,5),(1,2),(1,3),(1,4),(2,5),(3,4),(3,5),(4,5)),
}
K = 6

def edge(u,v):
    return min(u,v),max(u,v)

def cyc(w):
    return min(w[i:]+w[:i] for i in range(len(w)))

def canon(w):
    tab = {}
    return tuple(tab.setdefault(v,len(tab)) for v in w)

@lru_cache(None)
def words(n,k):
    if not n:
        return ((),)
    return tuple(w+(i,) for w in words(n-1,k)
                 for i in range(min(k,max(w,default=-1)+2)))

def neighbors(E):
    n = 1+max(max(e) for e in E)
    A = [[] for _ in range(n)]
    for u,v in sorted(E):
        A[u].append(v)
        A[v].append(u)
    return tuple(tuple(sorted(ns)) for ns in A)

def skeletons(H):
    groups = []
    for v,ns in enumerate(neighbors(H)):
        groups.extend([v]*max(0,3-len(ns)))
    seen = set()
    for w in words(len(groups),len(groups)):
        if len(set(zip(groups,w)))<len(w):
            continue
        T = sorted(tuple(sorted(groups[i] for i in range(len(w)) if w[i]==t))
                   for t in set(w))
        E = frozenset(H)|frozenset((v,K+t) for t,ns in enumerate(T) for v in ns)
        if E not in seen:
            seen.add(E)
            yield E

def embeddings(E):
    A = neighbors(E)
    orders = [[(ns[0],)+t for t in permutations(ns[1:])] for ns in A]
    result = set()
    for R in product(*orders):
        todo = {(u,v) for u,ns in enumerate(A) for v in ns}
        fs = []
        while todo:
            u,v = next(iter(todo))
            f = []
            while (u,v) in todo:
                todo.remove((u,v))
                f.append(u)
                ns = R[v]
                u,v = v,ns[(ns.index(u)+1)%len(ns)]
            fs.append(cyc(tuple(f)))
        if len(A)-len(E)+len(fs)!=2:
            continue
        for i,r in enumerate(fs):
            if min(r)>=K:
                continue
            inside = tuple(sorted(fs[:i]+fs[i+1:]))
            result.add(min((r,inside),(cyc(r[::-1]),tuple(sorted(cyc(f[::-1]) for f in inside)))))
    return sorted(result)

def edges(F):
    return frozenset(edge(w[i-1],v) for w in F for i,v in enumerate(w))

COL = tuple(product(range(4),repeat=K))
ALL = (1<<len(COL))-1

@lru_cache(None)
def row(ns,m):
    good = 0
    for j,c in enumerate(COL):
        t = m
        for u in ns:
            t |= 1<<c[u]
        if t.bit_count()>=3:
            good |= 1<<j
    return good

@lru_cache(None)
def table(E):
    A = neighbors(E)
    inn = [tuple(u for u in ns if u<K) for ns in A[:K]]
    out = [tuple(u-K for u in ns if u>=K) for ns in A[:K]]
    assert all(len(ns)>=3 for ns in A[:K])
    pub = [(a-K,b-K) for a,b in E if a>=K]
    good,bad = [],[]
    for w in words(len(A)-K,4):
        if any(w[i]==w[j] for i,j in pub):
            continue
        mask = ALL
        for ns,ps in zip(inn,out):
            colors = 0
            for i in ps:
                colors |= 1<<w[i]
            mask &= row(ns,colors)
            if not mask:
                break
        if mask:
            c = COL[(mask&-mask).bit_length()-1]+w
            assert all(len({c[u] for u in ns})>=3 for ns in A[:K])
            good.append(w)
        else:
            bad.append(w)
    return good,bad

@lru_cache(None)
def dissections(a,b):
    if a+1==b:
        return ((),)
    D = []
    for k in range(1,b-a):
        for mid in combinations(range(a+1,b),k):
            idx = (a,*mid,b)
            for sub in product(*(dissections(i,j) for i,j in zip(idx,idx[1:]))):
                D.append((idx,)+sum(sub,()))
    return tuple(D)

@lru_cache(None)
def cap_languages(k):
    W = tuple(w for w in words(k,4) if all(w[i-1]!=c for i,c in enumerate(w)))
    languages = []
    for d in dissections(0,k-1):
        L = frozenset(w for w in W if all(
            all(w[f[i-1]]!=w[v] for i,v in enumerate(f)) and len({w[v] for v in f})<=3
            for f in d))
        assert L
        languages.append(("dissection",L))
    for i,j in combinations(range(k),2):
        if not 2<=j-i<=k-2:
            continue
        L = set()
        for w in W:
            a = set(range(4))-set(w[i:j+1])
            b = set(range(4))-set(w[j:]+w[:i+1])
            if any(x!=y for x in a for y in b):
                L.add(w)
        assert L
        languages.append(("two_adjacent_hubs",frozenset(L)))
    return languages

def cert(F,E):
    yes,no = table(E)
    if not no:
        return "all_public_words"
    if all(len(set(w))==4 for w in no):
        return "contract_U"
    if any(all(w[i]==w[j] for w in no) for i,j in combinations(range(len(no[0])),2)):
        return "one_edge_through_U"
    faces = [tuple(v-K for v in f if v>=K) for f in F]
    # Every public vertex has a neighbor in connected U, hence deleting
    # one public vertex does not disconnect this displayed skeleton.
    assert all(len(f)==len(set(f)) for f in faces)
    small = {pair for f in faces if len(f)<=3 for pair in combinations(sorted(f),2)}
    big = [f for f in faces if len(f)>3]
    eligible = [w for w in yes if all(w[i]!=w[j] for i,j in small)]
    if not eligible:
        return None
    if not big:
        return "separate_faces"
    if len(big)==1:
        f = big[0]
        proj = {canon(w[i] for i in f) for w in eligible}
        for kind,L in cap_languages(len(f)):
            if L<=proj:
                return kind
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
    c = cert((r,)+F,E)
    if c or depth==0:
        memo[key] = c
        return c
    n = max(max(e) for e in E)+1
    opts = []
    for a,f in enumerate(F):
        if len(f)<=3:
            continue
        for i,u in enumerate(f):
            v = f[(i+1)%len(f)]
            if min(u,v)>=K:
                continue
            ch = tuple(sorted(set(tuple(sorted(F[:a]+F[a+1:]+new))
                                  for new in children(f,i,E,n))))
            opts.append((int(max(u,v)>=K),len(ch),a,i,ch))
    for *_,cs in sorted(opts):
        if all(refine(r,C,depth-1,memo) for C in cs):
            memo[key] = "forced_bounded_triangle"
            return memo[key]
    memo[key] = None
    return None

start = monotonic()
for name,H in cores.items():
    s = Counter()
    pending = []
    for E in skeletons(H):
        s["tip_graphs"] += 1
        layouts = embeddings(E)
        s["planar_tip_graphs"] += bool(layouts)
        for r,F in layouts:
            s["rooted_embeddings"] += 1
            c = cert((r,)+F,E)
            if c:
                s[c] += 1
            else:
                pending.append((r,F))
    print("CORE",name,"AT_DEPTH_ZERO",dict(s),"PENDING",len(pending),flush=True)
    for d in range(1,5):
        if not pending or monotonic()-start>200:
            break
        memo = {}
        pending = [(r,F) for r,F in pending if not refine(r,F,d,memo)]
        print("DEPTH",d,"UNRESOLVED",len(pending),"BRANCH_CERTS",
              dict(Counter(v for v in memo.values() if v)),flush=True)
    if pending:
        r,F = pending[0]
        print("FIRST_UNRESOLVED",name,"OUTER",r,"BOUNDED",F,flush=True)
    if monotonic()-start>200:
        break
print("TABLES",table.cache_info(),"SECONDS",round(monotonic()-start,1))
```
