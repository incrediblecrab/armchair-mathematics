```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from time import monotonic
import networkx as nx

# Generate kernels by open ears. The first cycle plus its first ear
# suppresses to a triple edge. Each subsequent ear splits two edges
# (possibly the same edge twice) and joins the two new junctions.
def graph(n, edges):
    g = nx.Graph()
    g.add_nodes_from(range(n))
    for (u,v),m in Counter(tuple(sorted(e)) for e in edges).items():
        g.add_edge(u,v,m=m)
    return g

def edge_list(g):
    return sorted((min(u,v),max(u,v)) for u,v,d in g.edges(data=True)
                  for _ in range(d["m"]))

def match(a,b):
    return a["m"] == b["m"]

def generate(prev,n):
    bins = defaultdict(list)
    for old in prev:
        es = edge_list(old)
        for i,j in combinations_with_replacement(range(len(es)),2):
            a,b = es[i]
            if i==j:
                add = [(a,n),(n,n+1),(n,n+1),(n+1,b)]
            else:
                c,d = es[j]
                add = [(a,n),(b,n),(c,n+1),(d,n+1),(n,n+1)]
            g = graph(n+2,[e for k,e in enumerate(es) if k!=i and k!=j]+add)
            key = (tuple(sorted(d["m"] for _,_,d in g.edges(data=True))),
                   sum(nx.triangles(g).values()))
            if not any(nx.is_isomorphic(g,h,edge_match=match) for h in bins[key]):
                bins[key].append(g)
    return [g for gs in bins.values() for g in gs]

def roots(g):
    es = edge_list(g)
    unseen = set(es)
    autom = list(nx.isomorphism.GraphMatcher(g,g,edge_match=match).isomorphisms_iter())
    while unseen:
        u,v = min(unseen)
        unseen -= {tuple(sorted((p[u],p[v]))) for p in autom}
        out = es.copy()
        out.remove((u,v))
        yield out+[(u,len(g)),(v,len(g))]

# Exact color/occupancy frontier DP. An integer bitset indexes all layouts
# of the processed edges in base three. Retiring a junction merges states
# only after all of its incidence checks and its imbalance are accounted for.
def ordered(edges):
    m = len(edges)
    allmask = (1<<m)-1
    incident = [0]*(1+max(max(e) for e in edges))
    for k,(u,v) in enumerate(edges):
        incident[u] |= 1<<k
        incident[v] |= 1<<k
    @lru_cache(None)
    def score(sub):
        if not sub:
            return 0,-1
        live = sum(bool(inc&sub) and bool(inc&~sub) for inc in incident)
        cost = (4**live)*(3**sub.bit_count())
        best = min((score(sub^(1<<k))[0],k)
                   for k in range(m) if sub>>k&1)
        return cost+best[0],best[1]
    sub = allmask
    seq = []
    while sub:
        k = score(sub)[1]
        seq.append(edges[k])
        sub ^= 1<<k
    score.cache_clear()
    return seq[::-1]

@lru_cache(None)
def options(l,r):
    a = int(l==r)
    result = [[(a,a,0)],[],[]]
    for c in (0,1):
        i,j = int(l==c),int(r==c)
        if i+j<=1:
            result[1].append((i,j,0))
            result[2].append((i,j,2*c-1))
            if i+j==0:
                result[2].append((i,j,0))
    return result

def analyze(n,edges):
    es = ordered(edges)
    m = len(es)
    root = 1<<n
    future = [root]*(m+1)
    for k in reversed(range(m)):
        u,v = es[k]
        future[k] = future[k+1] | (1<<u) | (1<<v)
    seen = root
    stride = 1
    dp = {(root,0,-n//2):1}
    for k,(u,v) in enumerate(es):
        uv = (1<<u)|(1<<v)
        fresh = uv & ~seen
        seen |= uv
        keep = future[k+1]
        assignments = [0]
        for t in (u,v):
            if fresh>>t&1:
                assignments += [x|(1<<t) for x in assignments]
        trans = {}
        for given in (0,1<<u,1<<v,uv):
            if given&fresh:
                continue
            tlist = []
            for ext in assignments:
                col = given|ext
                opts = options((col>>u)&1,(col>>v)&1)
                for digit,ch in enumerate(opts):
                    for i,j,z in ch:
                        tlist.append((digit,ext,(i<<u)|(j<<v),ext.bit_count()+z))
            trans[given] = tlist
        nxt = {}
        for (color,used,j),old in dp.items():
            shifts = (old,old<<stride,old<<(2*stride))
            for d,ext,need,dj in trans[color&uv]:
                if need&used:
                    continue
                key = ((color|ext)&keep,(used|need)&keep,j+dj)
                nxt[key] = nxt.get(key,0) | shifts[d]
        dp = nxt
        stride *= 3
    S,F = defaultdict(int),defaultdict(int)
    for (color,used,j),bits in dp.items():
        assert color==root and used in (0,root)
        S[1+2*j] |= bits
        if not used:
            F[1+2*j] |= bits
    allbits = (1<<stride)-1
    legal = 0
    for bits in S.values():
        legal |= bits
    assert legal==allbits
    a,b = S[1],F[-1]
    bad = allbits & ~(a|b)
    stat = [(a&~b).bit_count(),(b&~a).bit_count(),(a&b).bit_count(),bad.bit_count()]
    hist = Counter()
    reps = {}
    exceptional = allbits & ~a
    while exceptional:
        bit = exceptional & -exceptional
        exceptional -= bit
        sig = (tuple(sorted(z for z,bs in S.items() if bs&bit)),
               tuple(sorted(z for z,bs in F.items() if bs&bit)))
        hist[sig] += 1
        index = bit.bit_length()-1
        words = "".join(".AB"[(index//(3**k))%3] for k in range(m))
        bare = [e for e,w in zip(es,words) if w=="."]
        simple = len(bare)==len(set(bare))
        if sig not in reps or (simple and not reps[sig][0]):
            reps[sig] = (simple,es,words)
    return stat,hist,reps

start = monotonic()
kernels = [graph(2,[(0,1)]*3)]
for n in (2,4,6,8):
    if n>2:
        kernels = generate(kernels,n-2)
    total = [0]*4
    h = Counter()
    reps = {}
    rooted = 0
    for g in kernels:
        for es in roots(g):
            st,hist,ex = analyze(n,es)
            total = [x+y for x,y in zip(total,st)]
            h.update(hist)
            for s,e in ex.items():
                if s not in reps or (e[0] and not reps[s][0]):
                    reps[s] = e
            rooted += 1
    print("junctions",n,"unrooted",len(kernels),"edge-rooted",rooted,
          "layouts",sum(total),"S-only,F-only,both,neither",total,
          "seconds",round(monotonic()-start,1),flush=True)
    print("all signatures lacking 1 in S, frequencies:",dict(h),flush=True)
    if n<=6:
        assert total=={2:[14,1,66,0],4:[123,2,6436,0],6:[743,3,707842,0]}[n]
    if n==8:
        for s in reps:
            print("exceptional signature",s,"example (simple, ordered edges, layout), root=8:",
                  reps[s],flush=True)
```
