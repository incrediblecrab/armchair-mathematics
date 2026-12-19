```python
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations
from math import isqrt

# Arbitrarily many shared witnesses on cycle cores with two independently
# chorded windows. Prove a safe marginal bound for this subfamily before
# pruning; do not assume the private-leaf cutoff for general shared supports.
Q = 10**20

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
            if d[v]<0:
                d[v] = d[u]+1
                q.append(v)
    return d

def cliques(xs,ds,P=()):
    for i,v in enumerate(xs):
        B = P+(v,)
        yield B
        yield from cliques([w for w in xs[i+1:] if ds[v][w]<=2],ds,B)

def extend(g,B):
    h = g+[list(B)]
    for v in B:
        h[v] = g[v]+[len(g)]
    return h

cnt = Counter()
best = {}
cores_by_rank = Counter()

def test(n,chords):
    g = [[(i-1)%n,(i+1)%n] for i in range(n)]
    for u,v in chords:
        g[u].append(v)
        g[v].append(u)
    ds = [bfs(g,u) for u in range(n)]
    sets = list(cliques(list(range(n)),ds))
    omega = max(map(len,sets))
    cnt["generated distinct labeled cores"] += 1
    if omega>6:
        cnt["omitted: admissible support size >6"] += 1
        return
    rank0 = len(chords)+1
    cores_by_rank[rank0] += 1
    ecc = list(map(max,ds))
    r = min(ecc)
    centers = [i for i in range(n) if ecc[i]==r]
    full = (1<<len(centers))-1
    mask = [sum(1<<j for j,c in enumerate(centers)
                if all(ds[c][v]==r for v in B)) for B in sets]
    at = [[i for i,m in enumerate(mask) if m>>j&1]
          for j in range(len(centers))]
    shared = [i for i,B in enumerate(sets) if len(B)>=2]

    # Remove duplicate singleton leaves first (their marginal cost is
    # positive even without restrictions). Now every old support has at most
    # one leaf neighbor. In any subsequent ordering the support has mean
    # neighbor inverse-sqrt-degree <= (1+sqrt(2))/3: if it has a leaf
    # it has degree >=3, and otherwise the mean is <=1/sqrt(2).
    # If old degree is d, incident old-weight loss charged to that support,
    # multiplied by sqrt(d+1), is at most that mean /(1+sqrt(1+1/d)).
    # This is < (1+sqrt(2))/6 < 1/sqrt(6). Even double-charging an old edge
    # whose two ends change therefore leaves every witness marginal positive.
    # This permits pruning *unbounded* multiplicities on THESE cores.
    threshold = (r+2)*Q  # prove a unit gap or find smaller relaxed endpoints
    seen = set()
    def visit(h,I,covered,has_shared):
        key = frozenset(I)
        if key in seen:
            return
        seen.add(key)
        w = weights(h)
        lo,hi = bounds(w)
        if lo >= threshold:
            cnt["branches certified gap >=1"] += 1
            return
        if covered==full and has_shared:
            # Relaxation includes any terminal with a new vertex of ecc <=r.
            # Its R still lower-bounds descendants, whose radius is <=r+1.
            cnt["covered terminals below unit cutoff"] += 1
            ee = [max(bfs(h,u)) for u in range(len(h))]
            rad = min(ee)
            assert rad<=r+1
            gap = lo-(r+1)*Q,hi-(r+1)*Q
            cnt["relaxed endpoint positive"] += gap[0]>0
            cnt["covered terminal failed radius rise"] += rad!=r+1
            data = (n,chords,tuple(sets[i] for i in I),centers,r,rad,
                    tuple(ee[n:]),sorted(w.items()))
            for group in (["all","old rank>=5"] if rank0>=5 else ["all"]):
                for typ in (["relaxed","attained"] if rad==r+1 else ["relaxed"]):
                    k = group,typ
                    if k not in best or gap[0]<best[k][0][0]:
                        best[k] = gap,data
            if gap[0]<=0:
                print("NONPOSITIVE RELAXATION",gap,data,flush=True)
                if rad==r+1 and gap[1]<0:
                    raise SystemExit
            return
        if covered != full:
            j = min((j for j in range(len(at)) if not (covered>>j&1)),
                    key=lambda j:len(at[j]))
            choices = at[j]
        else:
            # Includes a redundant shared witness covering no center.
            choices = shared
        for i in choices:
            visit(extend(h,sets[i]),I+(i,),covered|mask[i],
                  has_shared or len(sets[i])>=2)
    visit(g,(),0,False)

for n in range(9,27):
    pool = set()
    for s in range(1,n//2+1):
        possible = sorted({(u+a,u+b) for u in (0,s)
                           for a,b in ((0,2),(0,3),(1,3))})
        for k in range(len(possible)+1):
            pool.update(combinations(possible,k))
    for ch in sorted(pool):
        test(n,ch)

print("Counts",dict(cnt),"tested cores by old cycle rank",sorted(cores_by_rank.items()))
print("Relaxed score is R-(old radius+1); all interval endpoints divided by",Q)
print("Data: cycle order, extra edges, witness neighborhoods, old centers, old/new radii, witness eccentricities, final degree-product histogram")
for k,item in best.items():
    print(k,item)
```
