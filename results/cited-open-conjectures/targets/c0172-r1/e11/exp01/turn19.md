```python
import itertools as I
from collections import Counter, defaultdict
from functools import lru_cache as cache
import time
import networkx as nx
import numpy as np

start = time.monotonic()

def canon(w):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in w)

def norm(w,e,n):
    V = [v[i:]+v[:i] for v in (w,w[::-1]) for i in range(len(w))]
    b = min(map(canon,V))
    best = None
    for v in V:
        if canon(v)!=b: continue
        seen = list(dict.fromkeys(v))
        for tail in I.permutations(sorted(set(range(n))-set(seen))):
            q = {x:i for i,x in enumerate(seen+list(tail))}
            rec = tuple(sorted(tuple(sorted((q[x],q[y]))) for x,y in e))
            if best is None or rec<best: best = rec
    return b,best

@cache(None)
def adj(e):
    a = [0]*8
    for x,y in e:
        a[x] |= 1<<y
        a[y] |= 1<<x
    return tuple(a)

@cache(None)
def abstract(a):
    c = tuple(s.bit_count() for s in a)
    while True:
        sig = [(h,tuple(sorted(c[j] for j in range(8) if s>>j&1))) for h,s in zip(c,a)]
        labels = {s:i for i,s in enumerate(sorted(set(sig)))}
        t = tuple(labels[s] for s in sig)
        if len(set(c))==len(set(t)):
            c = t
            break
        c = t
    classes = [tuple(i for i,h in enumerate(c) if h==v) for v in sorted(set(c))]
    return min(tuple(sum(1<<j for j in range(i) if a[x]>>w[j]&1) for i,x in enumerate(w))
               for prod in I.product(*(I.permutations(q) for q in classes)) for w in [sum(prod,())])

L = {((0,1),((0,1),))}
for n in range(2,8):
    L = {norm(w[:i]+(x,n)+w[i:],e+((x,n),),n+1)
         for w,e in L for i,x in enumerate(w)}
C = set(L)
while L:
    N = set()
    for w,e in L:
        a = adj(e)
        D = sum(max(0,3-s.bit_count()) for s in a)
        excess = 21-len(w)-len(e)
        for i in range(len(w)):
            v = w[i:]+w[:i]
            x = v[0]
            for h in range(2,len(v)-1 if not excess else 3):
                z = v[h]
                if x!=z and not (a[x]>>z&1) and D-(a[x].bit_count()<3)-(a[z].bit_count()<3)>=6:
                    N.add(norm((x,)+v[h:],e+((x,z),),8))
    L = N-C
    C.update(L)
O = {abstract(adj(e)) for w,e in C if len(w)+len(e)==21}
F = {abstract(adj(e)) for w,e in C}
# Independent census: every connected eight-vertex graph has a vertex
# whose deletion leaves a connected seven-vertex graph.
catalog = {}
for g in nx.graph_atlas_g():
    if len(g)!=7 or not nx.is_connected(g): continue
    for s in range(1,128):
        a = tuple(sum(1<<j for j in g[i]) | ((s>>i&1)<<7) for i in range(7))+(s,)
        if sum(max(0,3-x.bit_count()) for x in a)<6: continue
        q = abstract(a)
        if q in catalog: continue
        G = nx.Graph()
        G.add_nodes_from(range(8))
        G.add_edges_from((i,j) for i in range(8) for j in range(i) if q[i]>>j&1)
        catalog[q] = nx.check_planarity(G)[0]
planar = {q for q,ok in catalog.items() if ok}
assert O <= F <= planar
print("distinct abstract connected planar eight-vertex graphs with deficit >=6:",len(planar),
      "triangular-core open geometry",len(O),"active-face geometry",len(F),
      "not represented in either",len(planar-F),"active plane records",len(C),
      "seconds",round(time.monotonic()-start,1),flush=True)

def cycle(p):
    return min(v[i:]+v[:i] for v in (p,p[::-1]) for i in range(len(p)))

@cache(None)
def patches(w):
    n = len(w)
    out = set()
    if len(set(w))==n: out.add((sum(1<<x for x in w),))
    M = {}
    for i in range(n):
        s = 1<<w[i]
        for j in range(1,n):
            v = 1<<w[(i+j)%n]
            if s&v: break
            s |= v
            M[i,j] = s
    for k in range(2,n+1):
        for cuts in I.combinations(range(n),k):
            p = tuple(M.get((s,(t-s)%n),0) for s,t in zip(cuts,cuts[1:]+cuts[:1]))
            if all(p): out.add(cycle(p))
    return sorted(out)

pc = np.array([i.bit_count() for i in range(256)],np.uint8)
ids = np.random.default_rng(349).permutation(65536).astype(np.uint32)
bits = [(1<<((ids>>(2*i))&3)).astype(np.uint8) for i in range(8)]
def bitset(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def union(xs):
    a = 0
    for x in xs: a |= x
    return a
@cache(None)
def inside(s):
    if not s: return np.zeros(65536,np.uint8)
    b = s&-s
    return inside(s-b)|bits[b.bit_length()-1]
@cache(None)
def tests(s,h):
    v = inside(s)
    B = np.packbits(pc[v[None,:]|np.arange(16,dtype=np.uint8)[:,None]]>=h,
                    axis=1,bitorder="little")
    masks = tuple(int.from_bytes(x.tobytes(),"little") for x in B)
    reliable = tuple(bitset((pc[v]>=h)|((v&m)!=0)) if h==3 else (1<<65536)-1
                     for m in (0,4,8,12))
    return masks,reliable,B.view("<u8")[:,:16].copy()

def certifier(a):
    @cache(None)
    def certified(hs,p3,p2,v3,v2,v23):
        S = -1
        anchors = []
        for i,(s,h) in enumerate(zip(a,hs)):
            m = 1<<i
            M,R,_ = tests(s,h)
            z = 2*bool(p3&m)+bool(p2&m)
            if z: S &= R[z]
            elif v23&m: anchors.append((M[1],M[2]))
            elif v3&m: anchors.append((M[1],M[2],M[4]))
            elif v2&m: anchors.append((M[1],M[2],M[8]))
            else: S &= M[0]
            if not S: return False
        def rec(j,m):
            return bool(m) and (j==len(anchors) or all(rec(j+1,m&b) for b in anchors[j]))
        return rec(0,S)
    return certified

left = defaultdict(list)
stats = Counter()
represented = set()
for w,e in sorted(C):
    a = adj(e)
    P = patches(w)
    if P: represented.add(abstract(a))
    cert = certifier(a)
    for p in P:
        k = len(p)
        d = tuple(min(3,s.bit_count()+sum(q>>i&1 for q in p)) for i,s in enumerate(a))
        stats["records"] += 1
        es = tuple(x&y for x,y in zip(p,p[1:]+p[:1])) if k>1 else (0,)
        allp,pair = union(p),union(es)
        if cert(d,pair,0,allp&~pair,0,0):
            stats["one hub sufficient"] += 1
            continue
        for s,t in sorted(I.combinations(range(k),2),key=lambda q:abs(k-2*(q[1]-q[0]))):
            p3,p2 = union(es[s:t]),union(es[:s]+es[t:])
            no = ~(p3|p2)
            v23 = no&(p[s]|p[t])
            v3 = (no&~v23)&union(p[s:t+1])
            v2 = (no&~(v23|v3))&allp
            if cert(d,p3,p2,v3,v2,v23):
                stats["two hubs sufficient"] += 1
                break
        else: left[k].append((w,e,p,d))
    cert.cache_clear()

assert stats["records"]==592316 and sum(map(len,left.values()))==1938
print("closed contact: represented abstract cores",len(represented),"first stage",dict(stats),
      "seconds",round(time.monotonic()-start,1),flush=True)

def words(k):
    def rec(w,h):
        if len(w)==k: yield w; return
        for c in range(min(4,h+2)):
            if (w and c==w[-1]) or (k>1 and len(w)==k-1 and c==w[0]): continue
            yield from rec(w+(c,),max(h,c))
    yield from rec((),-1)

totalmiss = 0
for k,L in sorted(left.items()):
    W = tuple(words(k))
    V = np.array(W,np.uint8).T
    full = (1<<len(W))-1
    @cache(None)
    def colors(y):
        if not y: return np.zeros(len(W),np.uint8)
        b = y&-y
        return colors(y-b)|(1<<V[b.bit_length()-1])
    freq,ex = Counter(),{}
    for w,e,p,d in L:
        a = adj(e)
        Y = [sum((s>>i&1)<<j for j,s in enumerate(p)) for i in range(8)]
        A = [(s,h,colors(y),tests(s,h)) for s,h,y in zip(a,d,Y)]
        poss = np.ones(len(W),bool)
        mid = np.full((len(W),16),np.iinfo(np.uint64).max,dtype=np.uint64)
        for s,h,x,(_,_,v) in A:
            poss &= s.bit_count()+pc[x]>=h
            mid &= v[x]
        bad = ~poss
        for j in np.flatnonzero(poss & ~np.any(mid,axis=1)):
            rem = -1
            for _,_,x,(v,_,_) in A:
                rem &= v[x[j]]
                if not rem: bad[j]=True; break
        b = bitset(bad)
        freq[b] += 1
        ex.setdefault(b,(w,e,p))
    pending = set(freq)
    H = Counter()
    def probe(r,key):
        assert r
        hit = [b for b in pending if not r&b]
        H[key] += sum(freq[b] for b in hit)
        pending.difference_update(hit)
    neq = [[bitset(V[i]!=V[j]) for j in range(k)] for i in range(k)]
    @cache(None)
    def polygons(i,j):
        if j<=i+1: return (full,)
        return tuple({p&q&neq[i][j] for m in range(i+1,j)
                      for p in polygons(i,m) for q in polygons(m,j)})
    for r in polygons(0,k-1):
        probe(r,("polygon",0))
        if not pending: break
    @cache(None)
    def missing(arc):
        y = sum(1<<v for v in arc)
        return tuple(bitset((colors(y)&1<<c)==0) for c in range(4))
    def hubrels(J):
        q = len(J)
        M = missing(J)
        yield 1,union(M)
        for h in range(2,min(q,3)+1):
            for cut in I.combinations(range(q),h):
                arcs = [missing(J[s:t+1] if s<t else J[s:]+J[:t+1])
                        for s,t in zip(cut,cut[1:]+cut[:1])]
                r = 0
                for cs in I.permutations(range(4),h):
                    z = full
                    for arc,c in zip(arcs,cs): z &= arc[c]
                    r |= z
                yield h,r
    layer = {(tuple(range(k)),full)}
    depth = 0
    while pending and layer:
        nxt = set()
        for J,extra in sorted(layer):
            for h,r in hubrels(J):
                probe(r&extra,("ears+hub",depth,h))
                if not pending: break
            if not pending: break
            if len(J)>3:
                for i in range(len(J)):
                    x,y = J[i-1],J[(i+1)%len(J)]
                    nxt.add((J[:i]+J[i+1:],extra&neq[x][y]))
        layer = nxt
        depth += 1
    miss = sum(freq[b] for b in pending)
    totalmiss += miss
    print("width",k,"records needing exact raw-bad comparison",len(L),
          "direct certificates",{t:n for t,n in H.items() if n},"uncertified",miss,
          "first miss",next((ex[b] for b in pending),None),flush=True)
    colors.cache_clear()
    missing.cache_clear()
    polygons.cache_clear()

print("closed direct certificates",stats["records"]-totalmiss,"of",stats["records"],
      "open and closed direct certificates combined",5003766+stats["records"]-totalmiss,
      "of",5003766+stats["records"],"seconds",round(time.monotonic()-start,1),flush=True)
```
