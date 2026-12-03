```python
import itertools as it
import time
from collections import Counter, defaultdict
from functools import cache
import networkx as nx

# Closed rings with two ports per block. Bound the number of vertices in a
# port, NOT the overlap of the two ports. Use unrestricted maximum-set
# signatures rather than the seven sufficient triplet states.
start = time.monotonic()
D = [tuple((a+s*j)%7 for j in range(7)) for s in (1,-1) for a in range(7)]
I = [m for m in range(128) if all(not (m>>j & m>>((j+1)%7) & 1) for j in range(7))]
ix = {m:j for j,m in enumerate(I)}

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def maxima(g):
    adj = [sum(1<<j for j in g[i]) for i in range(len(g))]
    @cache
    def a(s):
        if not s:
            return 0
        b = s & -s
        r = s ^ b
        return max(a(r),1+a(r & ~adj[b.bit_length()-1]))
    def gen(s,m):
        if not s:
            yield m
            return
        b = s & -s
        r = s ^ b
        q = r & ~adj[b.bit_length()-1]
        if a(r)==a(s):
            yield from gen(r,m)
        if 1+a(q)==a(s):
            yield from gen(q,m|b)
    s = (1<<len(g))-1
    ans = a(s), tuple(gen(s,0))
    a.cache_clear()
    return ans

blocks, raw = [], {}
g = nx.cycle_graph(5)
for t,v in enumerate((0,2,5,8),1):
    x,y = g[v]
    b = len(g)
    g.remove_node(v)
    nx.add_path(g,(v,b,b+1,b+2))
    g.add_edges_from(it.product((x,y),(v,b+2)))
    def pent(p):
        if len(p)==5:
            if p[0] in g[p[-1]] and p[1]<p[-1]:
                yield p
        else:
            for w in g[p[-1]]:
                if w>p[0] and w not in p:
                    yield from pent(p+(w,))
    fs = sorted(f for u in g for f in pent((u,)))
    cs = [frozenset(tuple(sorted((u,f[j-1]))) for j,u in enumerate(f)) for f in fs]
    H = set()
    def hit(s):
        miss = next((p for p in cs if p.isdisjoint(s)),None)
        if miss is None:
            assert len(s)==t+1
            H.add(tuple(sorted(s)))
        elif len(s)<=t:
            for e in miss:
                hit(s|{e})
    hit(set())
    for F in sorted(H):
        h = g.copy()
        added = {}
        for u,w in F:
            b = len(h)
            h.remove_edge(u,w)
            nx.add_path(h,(u,b,b+1,w))
            added[u,w],added[w,u] = (b,b+1),(b+1,b)
        faces = [tuple(v for j,u in enumerate(f) for v in (u,)+added.get((u,f[(j+1)%5]),()))
                 for f in fs]
        alpha,ms = maxima(h)
        assert 2*len(h)-5*alpha == -1
        vm = [sum(1<<j for j,m in enumerate(ms) if m>>u&1) for u in range(len(h))]
        tabs = []
        for f in faces:
            tb = {0:(1<<len(ms))-1}
            for j,u in enumerate(f):
                nt = {}
                for s,m in tb.items():
                    z = m & vm[u]
                    if z:
                        nt[s|(1<<j)] = z
                    if m^z:
                        nt[s] = m^z
                tb = nt
            tabs.append({ix[s]:m for s,m in tb.items()})
        bi = len(blocks)
        blocks.append((t,F,h,alpha))
        for i,j in it.product(range(len(fs)),repeat=2):
            r = [0]*29
            for u,m in tabs[i].items():
                r[u] = sum(1<<v for v,n in tabs[j].items() if m&n)
            raw.setdefault(tuple(r),(bi,faces[i],faces[j]))
print("blocks, distinct unrestricted two-face relations:",len(blocks),len(raw),flush=True)

def verify(desc):
    h = len(desc)
    uf = nx.utils.UnionFind()
    for i,(bi,left,right) in enumerate(desc):
        for v in blocks[bi][2]:
            uf[i,v]
        j = (i+1)%h
        for u,v in zip(right,desc[j][1]):
            uf.union((i,u),(j,v))
    cs = sorted(sorted(c) for c in uf.to_sets())
    mp = {v:i for i,c in enumerate(cs) for v in c}
    w = tuple(map(len,cs))
    q = nx.Graph()
    q.add_nodes_from(range(len(cs)))
    for i,(bi,_,_) in enumerate(desc):
        q.add_edges_from((mp[i,u],mp[i,v]) for u,v in blocks[bi][2].edges)
    if nx.number_of_selfloops(q):
        return "loop"
    og = 999
    for v in q:
        d = nx.single_source_shortest_path_length(q,v)
        og = min(og,min((d[x]+d[y]+1 for x,y in q.edges if d[x]%2==d[y]%2),default=999))
    if og<7:
        return "odd girth "+str(og)
    if not nx.check_planarity(q)[0]:
        return "nonplanar"
    adj = [sum(1<<j for j in q[i]) for i in range(len(q))]
    @cache
    def mw(s):
        if not s:
            return 0
        i = max(bits(s),key=lambda j:(s&adj[j]).bit_count())
        r = s ^ (1<<i)
        return max(mw(r),w[i]+mw(r & ~adj[i]))
    W,M = sum(w),mw((1<<len(q))-1)
    assert M<sum(blocks[b][3] for b,_,_ in desc) and 2*W>5*M
    print("CERTIFICATE: cyclically ordered (t,F,incoming,outgoing); edge list, weights, "
          "simple, planar, odd girth, W,M,2W-5M:",
          [(blocks[b][:2],l,r) for b,l,r in desc],sorted(q.edges),w,True,True,og,W,M,2*W-5*M,
          flush=True)
    raise SystemExit

def run(k):
    # A port of size <k can be enlarged on its two rims along its alignment.
    # No disjointness is assumed, so an enlargement need not avoid other ports.
    n = 1<<k
    mask = (1<<n)-1
    done = set()
    types = []
    for S in it.combinations(range(7),k):
        if S in done:
            continue
        embeddings = sorted({tuple(p[i] for i in S) for p in D})
        types.append(embeddings)
        done.update(tuple(sorted(e)) for e in embeddings)
    ps = [(i,e,tuple(sum(((m>>v)&1)<<j for j,v in enumerate(e)) for m in I))
          for i,es in enumerate(types) for e in es]
    @cache
    def proj(s,p):
        v = 0
        for i in bits(s):
            v |= 1<<ps[p][2][i]
        return v
    def rows(m):
        return [(m>>(n*j))&mask for j in range(n)]
    def tr(m):
        return sum(1<<(j*n+i) for i,x in enumerate(rows(m)) for j in bits(x))
    @cache
    def unions(m,x):
        if not x:
            return 0
        b = x&-x
        return ((m>>(n*(b.bit_length()-1)))&mask) | unions(m,x^b)
    def comp(a,b):
        return sum(unions(b,x)<<(n*i) for i,x in enumerate(rows(a)) if x)
    def minima(d):
        ans = {}
        for m in sorted(d,key=int.bit_count):
            if not any((o&m)==o for o in ans):
                ans[m] = d[m]
        return ans

    prim = defaultdict(dict)
    for r,(bi,f,g) in raw.items():
        for i,e,pr in ps:
            v = [0]*n
            for a,x in zip(pr,r):
                v[a] |= x
            nz = [(j*n,x) for j,x in enumerate(v) if x]
            for p,(l,ee,_) in enumerate(ps):
                d = prim[i,l]
                m = sum(proj(x,p)<<shift for shift,x in nz)
                if m not in d:
                    d[m] = ((bi,tuple(f[j] for j in e),tuple(g[j] for j in ee)),)
    A = {key:minima(d) for key,d in prim.items()}
    for (i,j),mats in A.items():
        assert all(tr(m) in A[j,i] for m in mats)
    print("port size, geometric types, distinct typed transfers, minimal typed transfers:",
          k,len(types),sum(map(len,prim.values())),sum(map(len,A.values())),flush=True)

    def tryrings(h,L,R,budget=24):
        worst = n*n
        zero = 0
        rejected = Counter()
        for (i,j),left in L.items():
            right = [(tr(b),v) for b,v in R[j,i].items()]
            for a,u in left.items():
                for bt,v in right:
                    z = (a&bt).bit_count()
                    worst = min(worst,z)
                    if z==0:
                        zero += 1
                        if sum(rejected.values())<budget:
                            rejected[verify(u+v)] += 1
        print("k, ring length, least joint cut signatures, empty minimal pairs, "
              "representative quotient rejections:",k,h,worst,zero,dict(rejected),flush=True)
        return zero
    tryrings(2,A,A)
    np = sum(len(A[i,j])*len(A[j,l]) for i,j,l in it.product(range(len(types)),repeat=3))
    if np>1600000 or time.monotonic()-start>210:
        print("product cutoff at",np,flush=True)
        return
    half = defaultdict(dict)
    for (i,j),left in A.items():
        for l in range(len(types)):
            d = half[i,l]
            for a,u in left.items():
                for b,v in A[j,l].items():
                    m = comp(a,b)
                    if m not in d:
                        d[m] = u+v
    B = {key:minima(d) for key,d in half.items()}
    print("port size, two-block products, distinct, minimal:",k,np,
          sum(map(len,half.values())),sum(map(len,B.values())),flush=True)
    assert all(tr(m) in B[j,i] for (i,j),d in B.items() for m in d)
    tryrings(3,A,B)
    tryrings(4,B,B)
    # If two-block minima ALL contain some one-block relation of the same
    # type, induction rules out obstructions on rings of arbitrary length.
    closed = all(any((a&m)==a for a in A[key]) for key,d in B.items() for m in d)
    print("every two-block product dominates a primitive of matching type:",closed,flush=True)
    proj.cache_clear()
    unions.cache_clear()

for k in (2,3,4):
    if time.monotonic()-start<180:
        run(k)
print("elapsed",round(time.monotonic()-start,1))
```
