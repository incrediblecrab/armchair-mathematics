```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from time import monotonic

# Reproduce the 22 unresolved selected-tip topologies, then use an additional
# fact about an actual embedding: exterior pieces in different faces of the
# displayed skeleton intersect only at displayed public vertices. If a piece
# has at most three such vertices, any assignment of distinct colors to them
# extends. Indeed, contract connected U outside that piece, retain spokes to
# its terminals, and replace the resulting <=3-spoke star by a clique; use 4CT.
Hlist = [
 ((0,1),(0,4),(1,2),(2,3)),
 ((0,1),(0,2),(0,4),(1,2),(2,3)),
 ((0,1),(0,4),(1,4),(2,3),(2,4),(3,4)),
 ((0,2),(0,3),(0,4),(1,2),(1,3),(1,4)),
 ((0,3),(0,4),(1,3),(1,4),(2,3),(2,4),(3,4))]
def edge(a,b):
    return min(a,b),max(a,b)

@lru_cache(None)
def words(k,ncol):
    if not k:
        return ((),)
    return tuple(w+(c,) for w in words(k-1,ncol)
                 for c in range(min(ncol,max(w,default=-1)+2)))

def canon(w):
    names = {}
    return tuple(names.setdefault(v,len(names)) for v in w)

def cyc(w):
    return min(w[i:]+w[:i] for i in range(len(w)))

def walks(R):
    darts = {(u,v) for u,ns in enumerate(R) for v in ns}
    faces = []
    while darts:
        u,v = next(iter(darts))
        f = []
        while (u,v) in darts:
            darts.remove((u,v))
            f.append(u)
            ns = R[v]
            u,v = v,ns[(ns.index(u)+1)%len(ns)]
        faces.append(cyc(tuple(f)))
    return faces

def neighborhoods(E):
    n = max(max(e) for e in E)+1
    return [tuple(i for i in range(n) if edge(i,v) in E) for v in range(n)]

def leaf_layouts(N,P):
    owners = tuple(v for v,ps in enumerate(P) for _ in ps)
    rows = []
    for v in range(5):
        ns = N[v]+tuple(5+i for i in P[v])
        rows.append((ns,) if len(N[v])==1 else
                    tuple((ns[0],)+t for t in permutations(ns[1:])))
    ans = set()
    for seq in product(*rows):
        R = seq+tuple((v,) for v in owners)
        F = walks(R)
        if len(R)-sum(map(len,R))//2+len(F)!=2:
            continue
        fo = [tuple(v-5 for v in f if v>=5) for f in F]
        ans.add(tuple(sorted(min(cyc(f),cyc(f[::-1])) for f in fo if f)))
    return ans

@lru_cache(None)
def ds(a,b):
    if a+1==b:
        return ((),)
    out = []
    for k in range(1,b-a):
        for mid in combinations(range(a+1,b),k):
            idx = (a,*mid,b)
            for sub in product(*(ds(i,j) for i,j in zip(idx,idx[1:]))):
                out.append((idx,)+sum(sub,()))
    return tuple(out)

@lru_cache(None)
def patterns(k):
    return tuple(w for w in words(k,k) if not any(
        w[a]==w[c] and w[b]==w[d] and w[a]!=w[b] for a,b,c,d in combinations(range(k),4)))

def topologies(face,P):
    for t in patterns(len(face)):
        ids = dict(zip(face,t))
        if any(len(s)==2 and s[0] in ids and ids[s[0]]==ids[s[1]] for s in P):
            continue
        ii = tuple(i for i in range(len(t)) if t[i]!=t[i-1]) or (0,)
        caps = [d for d in (ds(0,len(ii)-1) if len(ii)>=3 else ((),))
                if all(all(t[ii[f[i-1]]]!=t[ii[v]] for i,v in enumerate(f)) for f in d)]
        yield t,ii,caps

COL = tuple(product(range(4),repeat=5))
@lru_cache(None)
def priv(ns,seen):
    ok = 0
    for j,c in enumerate(COL):
        m = seen
        for u in ns:
            m |= 1<<c[u]
        if m.bit_count()>=3:
            ok |= 1<<j
    return ok

def accepted(N,P,w):
    a = (1<<len(COL))-1
    for ns,ps in zip(N,P):
        m = 0
        for i in ps:
            m |= 1<<w[i]
        a &= priv(ns,m)
        if not a:
            break
    return bool(a)

def recover(H):
    N = neighborhoods(H)
    P,z = [],0
    for ns in N:
        d = max(0,3-len(ns))
        P.append(tuple(range(z,z+d)))
        z += d
    yes,no = [],[]
    for w in words(z,4):
        if all(len({w[i] for i in ps})==len(ps) for ps in P):
            (yes if accepted(N,P,w) else no).append(w)
    hard = Counter()
    owner = {q:v for v,ps in enumerate(P) for q in ps}
    for faces in leaf_layouts(N,P):
        key = lambda w: tuple(canon(w[i] for i in f) for f in faces)
        failures = set(map(key,no))-set(map(key,yes))
        for topo in product(*(topologies(f,P) for f in faces)):
            B = [W for W in failures if all(
                all(t[i]!=t[j] or w[i]==w[j] for i,j in combinations(range(len(t)),2))
                and all(t[i]==t[i-1] or w[i]!=w[i-1] for i in range(len(t)))
                for w,(t,_,_) in zip(W,topo))]
            if not B:
                continue
            survive = {(1<<len(B))-1}
            for h,(t,ii,caps) in enumerate(topo):
                masks = set()
                for d in caps:
                    m = 0
                    for j,W in enumerate(B):
                        w = tuple(W[h][i] for i in ii)
                        if all(all(w[f[i-1]]!=w[v] for i,v in enumerate(f))
                               and len({w[v] for v in f})<=3 for f in d):
                            m |= 1<<j
                    masks.add(m)
                survive = {a&b for a in survive for b in masks}
                if 0 in survive:
                    break
            if 0 not in survive:
                tipsets = sorted(tuple(sorted(owner[i] for j,i in enumerate(face) if t[j]==g))
                                 for face,(t,_,_) in zip(faces,topo) for g in set(t))
                E = frozenset(H)|frozenset((v,5+i) for i,ns in enumerate(tipsets) for v in ns)
                hard[E] += 1
    return hard

def embeddings(E):
    N = neighborhoods(E)
    rows = [[(ns[0],)+t for t in permutations(ns[1:])] for ns in N]
    done = set()
    for R in product(*rows):
        F = walks(R)
        if len(N)-len(E)+len(F)!=2:
            continue
        for i,r in enumerate(F):
            if min(r)>=5:
                continue
            fs = tuple(sorted(F[:i]+F[i+1:]))
            done.add(min((r,fs),(cyc(r[::-1]),tuple(sorted(cyc(f[::-1]) for f in fs)))))
    return sorted(done)

def getedges(F):
    return frozenset(edge(w[i-1],v) for w in F for i,v in enumerate(w))

@lru_cache(None)
def possible(E):
    N = neighborhoods(E)
    assert all(len(ns)>=3 for ns in N[:5])
    ins = [tuple(v for v in ns if v<5) for ns in N[:5]]
    out = [tuple(v-5 for v in ns if v>=5) for ns in N[:5]]
    pe = [(i-5,j-5) for i,j in E if i>=5]
    yes,no = [],[]
    for w in words(len(N)-5,4):
        if all(w[i]!=w[j] for i,j in pe):
            (yes if accepted(ins,out,w) else no).append(w)
    return yes,no

def certificate(F,E):
    yes,no = possible(E)
    if not no:
        return "all"
    if all(len(set(w))==4 for w in no):
        return "hub"
    k = len(no[0])
    if any(all(w[i]==w[j] for w in no) for i,j in combinations(range(k),2)):
        return "one_edge"
    ports = [{v-5 for v in f if v>=5} for f in F]
    if max(map(len,ports))<=3:
        neq = set(e for s in ports for e in combinations(sorted(s),2))
        if any(all(w[i]!=w[j] for i,j in neq) for w in yes):
            return "separate_faces"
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
            if edge(a,b) in E or max(a,b)<5:
                break
            residual.append(cyc(arc))
        else:
            yield (cyc((u,v,w)),*residual)
    yield (cyc((u,v,n)),cyc((u,n)+t[1:]))

def refine(r,F,depth,stats,memo):
    key = (r,F,depth)
    if key in memo:
        return memo[key]
    E = getedges((r,)+F)
    cert = certificate((r,)+F,E)
    if cert:
        stats[cert] += 1
        memo[key] = True
        return True
    if not depth:
        return False
    n = max(max(e) for e in E)+1
    opts = []
    for k,f in enumerate(F):
        if len(f)<=3:
            continue
        for i,u in enumerate(f):
            v = f[(i+1)%len(f)]
            if min(u,v)>=5:
                continue
            ch = tuple(sorted(set(tuple(sorted(F[:k]+F[k+1:]+new))
                                  for new in children(f,i,E,n))))
            opts.append((int(max(u,v)>=5),len(ch),k,i,ch))
    for *_,kids in sorted(opts):
        if all(refine(r,C,depth-1,stats,memo) for C in kids):
            stats["triangle_split"] += 1
            memo[key] = True
            return True
    memo[key] = False
    return False

hard = Counter()
for H in Hlist:
    hard.update(recover(H))
print("RECOVERED",sum(hard.values()),"TIP_GRAPHS",len(hard),flush=True)
assert sum(hard.values())==22
start = monotonic()
tot = Counter()
for E,freq in hard.items():
    pending = embeddings(E)
    n0 = len(pending)
    tot["rooted_embeddings"] += n0
    counts = []
    for dep in range(5):
        stats,memo = Counter(),{}
        pending = [(r,F) for r,F in pending if not refine(r,F,dep,stats,memo)]
        counts.append((dep,len(pending),dict(stats)))
        if not pending or monotonic()-start>180:
            break
    print("SPOKES",sorted(e for e in E if e[1]>=5),"TOPOLOGY_MULT",freq,
          "EMBEDDINGS",n0,"DEPTH_REMAIN_CERTS",counts,
          "FIRST_UNRESOLVED",pending[0] if pending else None,flush=True)
    tot["certified"] += n0-len(pending)
    tot["unsettled"] += len(pending)
    if monotonic()-start>180:
        break
print("TOTAL",dict(tot),"TESTED_PRIVATE_TABLES",possible.cache_info())
```
