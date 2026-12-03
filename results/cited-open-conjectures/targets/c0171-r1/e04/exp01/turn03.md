```python
from collections import Counter, deque
from functools import lru_cache
from math import isqrt
from random import Random
import sympy as sp

# Between the two poles put a vertex for each nonempty proper cyclic
# interval of Z/k. Join intervals differing by one element, including
# empty/full as poles. Independently restrict the spokes at each pole.
# No hypothesis on automorphisms or which vertices are centers.
def interval_graph(k, lower, upper):
    full = (1 << k)-1
    masks = [0, full]
    for i in range(k):
        a = 0
        for j in range(k-1):
            a |= 1 << ((i+j) % k)
            masks.append(a)
    ix = {a:i for i,a in enumerate(masks)}
    assert len(ix) == k*(k-1)+2
    g = [[] for _ in masks]
    for u,a in enumerate(masks):
        for j in range(k):
            b = a ^ (1 << j)
            if a >= b or b not in ix:
                continue
            if (a == 0 and not (lower >> j & 1)) or (b == full and not (upper >> j & 1)):
                continue
            v = ix[b]
            g[u].append(v)
            g[v].append(u)
    return g, masks, ix

def bfs(g, source, skip=frozenset()):
    dist = [-1]*len(g)
    dist[source] = 0
    q = deque([source])
    while q:
        u = q.popleft()
        for v in g[u]:
            if dist[v] == -1 and v not in skip:
                dist[v] = dist[u]+1
                q.append(v)
    return dist

def edge_types(g, skip=frozenset()):
    deg = [len(ns)-sum(v in skip for v in ns) for ns in g]
    return Counter(tuple(sorted((deg[u],deg[v]))) for u,ns in enumerate(g)
                   if u not in skip for v in ns if u<v and v not in skip)

B = 1 << 100
@lru_cache(None)
def floorunit(q):
    return isqrt(B*B//q)
def exact(C):
    return sum(c/sp.sqrt(a*b) for (a,b),c in C.items())
def sign(C, integer=0):
    lo = hi = integer*B
    for (a,b),c in C.items():
        z = c*floorunit(a*b)
        lo += z+min(0,c)
        hi += z+max(0,c)
    if lo > 0 or hi < 0:
        return 1 if lo > 0 else -1
    return int(sp.sign(sp.simplify(exact(C)+integer)))

# The annulus of proper intervals is 2-connected: each of the pairs
# of consecutive size levels is a 2k-cycle, and consecutive cycles
# overlap on k vertices. Each pole has >=2 distinct neighbors.
# Thus every vertex is non-cut, even after restricting the spokes.
def inspect(k, lower, upper, tag):
    g,masks,ix = interval_graph(k, lower, upper)
    n = len(g)
    deg = list(map(len,g))
    delta,Delta = min(deg),max(deg)
    assert min(len(g[0]),len(g[1])) >= 2
    C = edge_types(g)
    good = set(range(n))
    signed = {}
    for u in range(n):
        if deg[u] > 4*delta:
            dif = C.copy()
            dif.subtract(edge_types(g,{u}))
            signed[u] = sign(dif)
            if signed[u] < 0:
                good.remove(u)
    ecc = []
    far = []
    for u in range(n):
        dist = bfs(g,u)
        assert min(dist) == 0
        e = max(dist)
        ecc.append(e)
        far.append(dist.index(e) if dist.count(e)==1 else -1)
    r = min(ecc)
    witnessed = {v for u,v in enumerate(far) if v>=0 and ecc[u]==r}
    missing = good-witnessed
    paired = len(witnessed)==n
    if paired:
        assert all(e==r for e in ecc)
        assert all(far[v]==u for u,v in enumerate(far))
    gap = sign(C,-r)
    assert gap >= 0
    stats[tag,"graphs"] += 1
    stats[tag,"large ratio"] += int(Delta>4*delta)
    stats[tag,"negative exact singleton exists"] += int(len(good)<n)
    stats[tag,"rejected by missing witness"] += int(bool(missing))
    stats[tag,"passed singleton witness filter"] += int(not missing)
    stats[tag,"passed but NOT fully paired"] += int(not missing and not paired)
    stats[tag,"fully paired"] += int(paired)
    if paired:
        auto = all(far[v] in g[far[u]] for u,ns in enumerate(g) for v in ns)
        stats[tag,"nonautomorphic paired"] += int(not auto)
    if not missing and not paired and "partial" not in samples:
        samples["partial"] = (k,lower,upper,r,Counter(ecc),sorted(set(range(n))-good),
                             sorted(set(range(n))-witnessed),C)
    return (r,C,Counter(ecc),signed,len(missing),paired)

stats = Counter()
samples = {}
rng = Random(473212)
for k in (9,12,16,19,20,24,28,32):
    full=(1<<k)-1
    r,C,es,signed,missing,paired = inspect(k,full,full,"intact")
    assert r==k and paired and not missing
    g,_,_ = interval_graph(k,full,full)
    dif = C.copy()
    dif.subtract(edge_types(g,{0}))
    formula = sp.sqrt(sp.Rational(k,3))+k*(1/sp.sqrt(3)-1/sp.sqrt(2))
    assert sp.simplify(exact(dif)-formula)==0
    if k in (19,20,32):
        print("Intact k =",k,"edge types",sorted(C.items()),"ecc",es,
              "R-R(delete pole) =",formula,"sign",sign(dif))
    # Deterministic spoke defects and independently sampled defects.
    even = sum(1<<j for j in range(0,k,2))
    small = (1 << (k//2))-1
    masks = [(full^1,full), (full^1,full^1), (full^1,full^2),
             (small,full), (small,small), (small,full^small),
             (even,full), (even,even), (even,full^even),
             (3,full), (3,3), (3,3<<(k//2))]
    for j in range(6):
        a,b = rng.getrandbits(k),rng.getrandbits(k)
        if min(a.bit_count(),b.bit_count()) >= 2:
            masks.append((a,b))
    for a,b in dict.fromkeys(masks):
        inspect(k,a,b,"restricted spokes")

for tag in ("intact","restricted spokes"):
    print(tag, {s:v for (t,s),v in stats.items() if t==tag})
print("First partial-witness survivor:",samples.get("partial"))

# Termwise certificate for averaging over a partition into h opposite
# pairs at common distance r>=3. For edge uv the two endpoint blocks
# delete the edge. For each endpoint of degree d, precisely d-1 of
# the other h-2 blocks remove a neighbor: no block has two neighbors.
# AM-GM bounds the rescaling product by the mean of the squared
# endpoint factors; the sum of those squares is h-1 at each end.
h,d=sp.symbols("h d", integer=True, positive=True)
total=(h-2-(d-1))+(d-1)*d/(d-1)
assert sp.simplify(total-(h-1))==0
print("Sum of squared rescalings at EACH edge endpoint =",sp.simplify(total))

# A separating opposite pair x,y in a 2-connected paired graph has a
# geodesic of length r through EACH component of G-{x,y}: a neighbor
# of x in it is at distance r-1 from y. For z in a different component
# write a=dist(x,z), b=dist(y,z). Its distances to position j on the
# geodesic are min(a+j,b+r-j). Uniqueness forces a+b=r and pairs z
# with position r-a. This gives <=1 vertex at each level outside the
# geodesic's component and rules out a third component. Check the
# integer layer argument exhaustively through radius 100.
checked=0
for r in range(2,101):
    for a in range(1,r):
        for b in range(max(1,r-a),r):
            js=[j for j in range(1,r) if min(a+j,b+r-j)>=r]
            assert js==list(range(r-a,b+1))
            assert (len(js)==1)==(a+b==r)
            checked+=1
print("Separator layer triples checked:",checked,
      "; only two induced length-r geodesics, i.e. C_(2r), can separate.")
```
