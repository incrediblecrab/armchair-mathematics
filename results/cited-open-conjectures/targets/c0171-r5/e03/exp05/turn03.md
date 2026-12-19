```python
from collections import Counter, deque
from functools import lru_cache
from math import isqrt

# Each support has many degree-two neighbors, but is still farthest from the
# unique old center. Test whether a genuinely radius-raising witness can
# have negative cost, including at the prospective threshold |B| = 9.
Q = 10**24
@lru_cache(None)
def inv(p):
    t = isqrt(Q*Q//p)
    return t, t + (p*t*t != Q*Q)

def weights(g):
    d = list(map(len,g))
    return Counter(d[u]*d[v] for u,row in enumerate(g) for v in row if u<v)

def bounds(w):
    return tuple(sum(m*inv(p)[i] for p,m in w.items()) for i in (0,1))

def bfs(g,s):
    d = [-1]*len(g)
    d[s] = 0
    q = deque([s])
    while q:
        u = q.popleft()
        for v in g[u]:
            if d[v] < 0:
                d[v] = d[u]+1
                q.append(v)
    return d

def build(mode,ts):
    k = len(ts)
    g = [[] for _ in range(k+1)]
    def vertex():
        g.append([])
        return len(g)-1
    def edge(u,v):
        g[u].append(v)
        g[v].append(u)
    # Root 0, supports 1..k. In "direct" they are joined to 0; in
    # "hub" they are joined to a common hub joined to 0.
    z = 0 if mode=="direct" else vertex()
    if z:
        edge(0,z)
    for i,t in enumerate(ts,1):
        edge(z,i)
        for _ in range(t):
            w = vertex()
            edge(0,w)
            edge(w,i)
    h = 1 + (mode=="hub")
    tail = [0]
    for _ in range(h+4):
        w = vertex()
        edge(tail[-1],w)
        tail.append(w)
    return g,tail

def run(mode,ts):
    k = len(ts)
    g,tail = build(mode,ts)
    c,e = tail[2],tail[-1]
    d = bfs(g,c)
    r = max(d)
    assert all(d[i]==r for i in range(1,k+1))
    # Tail end and support 1 force this radius; every path from the
    # tail end to any support passes through c at distance r from it.
    assert bfs(g,e)[1]==2*r and d[e]==r
    old = weights(g)
    a,b = bounds(old)
    j = len(g)
    g.append(list(range(1,k+1)))
    for i in range(1,k+1):
        g[i].append(j)
    dj = bfs(g,j)
    # Lower bound from endpoint pair; upper bound from explicit center BFS.
    rad = max(bfs(g,c))
    assert rad==(dj[e]+1)//2==r+1 and max(dj)>r
    new = weights(g)
    lo,hi = bounds(new)
    cost = lo-b,hi-a
    gap = lo-rad*Q,hi-rad*Q
    name = mode,tuple(sorted(Counter(ts).items()))
    data = name,len(g),r,rad,max(dj),sorted(old.items()),sorted(new.items())
    cnt["tested"] += 1
    cnt["positive gap"] += gap[0]>0
    cnt["positive cost"] += cost[0]>0
    cnt["negative cost"] += cost[1]<0
    def record(key,score):
        if key not in best or score < best[key][0]:
            best[key] = score,cost,gap,data
    if cost[1]<0:
        cnt["negative cost |B|<=8"] += k<=8
        keys = ["any negative cost"]
        if k==9:
            keys.append("negative cost |B|=9")
        if len(set(ts))>1:
            keys.append("negative cost asymmetric")
        for key in keys:
            record(key+" minimum n",(len(g),gap[1]))
            record(key+" minimum gap",(gap[1],len(g)))
    if gap[0]<=0:
        print("SIGN CHECK",cov if False else gap,data,flush=True)
        if gap[1]<0:
            raise SystemExit

cnt = Counter()
best = {}
for k in range(2,33):
    profiles = {(t,)*k for t in range(41)}
    for t in (0,1,2,3,4,6,8,12,16,24):
        for u in (t+1,2*t+3):
            for m in {1,k//2,k-1}:
                profiles.add((t,)*m+(u,)*(k-m))
    for mode in ("direct","hub"):
        for ts in sorted(profiles):
            run(mode,ts)
print("Counts",dict(cnt))
print("Interval endpoints are divided by",Q)
print("Data: (mode,(satellites per support, multiplicity)), final order, old/new radii, new witness eccentricity, old/new degree-product histograms")
for key,(_,cost,gap,data) in best.items():
    print(key,"cost",cost,"gap",gap,"data",data)
```
