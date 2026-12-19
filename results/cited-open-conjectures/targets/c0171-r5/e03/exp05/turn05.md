```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations
from math import isqrt
import networkx as nx

# Bound ALL future independent witnesses, including harmful redundant ones
# and arbitrarily many copies. At old vertex v put S=sum_{u~v}1/sqrt(d_u).
# If t further witnesses hit v and their sizes are <=k_v, its contribution
# to a lower bound on the change is
#   (t/sqrt(k_v)+S)/sqrt(d_v+t) - S/sqrt(d_v).
# Indeed, charge each changed old edge's loss to both changed ends using
# the OTHER end's current inverse square-root degree. This overcharges loss.
# The displayed function decreases then increases, so its integer minimum
# needs at most two t values. No monotonicity of the actual index is assumed.
Q = 10**20

@lru_cache(None)
def inv(d):
    t = isqrt(Q*Q//d)
    return t, t+(t*t*d != Q*Q)

def weights(g):
    d = list(map(len,g))
    return Counter(d[u]*d[v] for u,row in enumerate(g) for v in row if u<v)

def bounds(w):
    return tuple(sum(m*inv(p)[i] for p,m in w.items()) for i in (0,1))

def bfs(g,s):
    ds = [-1]*len(g)
    ds[s] = 0
    q = deque([s])
    while q:
        u = q.popleft()
        for v in g[u]:
            if ds[v]<0:
                ds[v] = ds[u]+1
                q.append(v)
    return ds

def loss(g,n,K):
    d = list(map(len,g))
    penalty = 0
    for v in range(n):
        a = inv(K[v])[0]                        # lower bound on Q/sqrt(k_v)
        S = sum(inv(d[u])[1] for u in g[v])     # upper bound on Q*S_v
        # The resulting lower function has its real minimum at
        # max(0,S/a-2*d). If the derivative at 0 is nonnegative, loss is 0.
        if S <= 2*d[v]*a:
            continue
        t0 = S//a - 2*d[v]
        def f(t):
            if t==0:
                return 0
            return ((a*t+S)*inv(d[v]+t)[0] - S*inv(d[v])[1])//Q
        penalty -= min(0,f(t0),f(t0+1))
    return penalty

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

stats = defaultdict(Counter)
examples = {}
def test(g,tag,kind):
    cnt = stats[kind]
    cnt["cores"] += 1
    n = len(g)
    rank = sum(map(len,g))//2-n+1
    target_extra = Q//2 if rank>=5 else 0
    ds = [bfs(g,v) for v in range(n)]
    ecc = list(map(max,ds))
    r = min(ecc)
    threshold = (r+1)*Q+target_extra
    ball = [sum(x<=2 for x in row) for row in ds]
    w0 = weights(g)
    lo,_ = bounds(w0)
    p = loss(g,n,ball)
    cnt["root allowed a loss"] += p>0
    if lo-p >= threshold:
        cnt["certified all at root"] += 1
        if p:
            k = kind,"smallest certified root slack allowing loss"
            value = lo-p-threshold
            if k not in examples or value < examples[k][0]:
                examples[k] = value,tag,n,r,rank,p,sorted(w0.items())
        return
    if n>23:
        cnt["unresolved large root"] += 1
        return
    sets = list(cliques(list(range(n)),ds))
    K = [1]*n
    for B in sets:
        for v in B:
            K[v] = max(K[v],len(B))
    centers = [v for v in range(n) if ecc[v]==r]
    full = (1<<len(centers))-1
    mask = [sum(1<<j for j,c in enumerate(centers)
                if all(ds[c][v]==r for v in B)) for B in sets]
    at = [[i for i,m in enumerate(mask) if m>>j&1]
          for j in range(len(centers))]
    shared = [i for i,B in enumerate(sets) if len(B)>=2]
    seen = set()
    unresolved = False
    def visit(h,I,covered,has_shared):
        nonlocal unresolved
        key = frozenset(I)
        if key in seen:
            return
        seen.add(key)
        w = weights(h)
        lo,hi = bounds(w)
        p = loss(h,n,K)
        if lo-p >= threshold:
            cnt["certified subtrees"] += 1
            return
        if covered==full and has_shared:
            # Descendants are NOT pruned as safe here. Record that this
            # branch is unresolved and check the actual frontier graph.
            unresolved = True
            cnt["unresolved frontiers"] += 1
            ee = [max(bfs(h,v)) for v in range(len(h))]
            rad = min(ee)
            assert rad<=r+1
            gap = lo-rad*Q,hi-rad*Q
            k = kind,"least actual unresolved-frontier gap"
            if k not in examples or gap[1]<examples[k][0]:
                examples[k] = gap[1],tag,n,r,rank,tuple(sets[i] for i in I),rad,gap,sorted(w.items())
            if gap[1]<0:
                print("HIT",tag,sorted((u,v) for u,row in enumerate(h) for v in row if u<v),
                      ee,sorted(w.items()),gap,flush=True)
                raise SystemExit
            return
        if covered==full:
            choices = shared
        else:
            j = min((j for j in range(len(at)) if not covered>>j&1),
                    key=lambda j:len(at[j]))
            choices = at[j]
        for i in choices:
            visit(extend(h,sets[i]),I+(i,),covered|mask[i],
                  has_shared or len(sets[i])>=2)
    visit(g,(),0,False)
    cnt["unresolved cores" if unresolved else "certified all after branching"] += 1

def addpath(g,a,L,b=None):
    k = len(g)
    t = L if b is None else L-1
    g.extend([] for _ in range(t))
    seq = [a]+list(range(k,k+t))+([] if b is None else [b])
    for u,v in zip(seq,seq[1:]):
        g[u].append(v)
        g[v].append(u)

for idx,A in enumerate(nx.graph_atlas_g()):
    k = len(A)
    if not (2<=k<=6) or not nx.is_connected(A):
        continue
    base = [list(A[u]) for u in range(k)]
    for a in range(k):
        for L in (5,6):
            h = [row.copy() for row in base]
            addpath(h,a,L)
            test(h,(idx,"tail",a,L),"block extensions")
    for a,b in combinations(range(k),2):
        for L in (6,7):
            h = [row.copy() for row in base]
            addpath(h,a,L,b)
            test(h,(idx,"ear",a,b,L),"block extensions")
        for s,t in ((2,3),(3,2),(3,3)):
            h = [row.copy() for row in base]
            addpath(h,a,s)
            addpath(h,b,t)
            test(h,(idx,"tails",a,s,b,t),"block extensions")
    for e,f in combinations(sorted(A.edges()),2):
        u,v = e
        a,b = f
        for L,M in ((4,5),(5,4),(5,5),(5,9)):
            h = [row.copy() for row in base]
            for i,j,z in ((u,v,L),(a,b,M)):
                h[i].remove(j)
                h[j].remove(i)
                addpath(h,i,z,j)
            test(h,(idx,"subdivide",e,L,f,M),"two subdivisions")

# Large diameter-two peripheral support pools, including both asymmetric
# negative-cost examples from turn 3. Bound all subsets and multiplicities
# by the ball-size relaxation; no exponential clique listing at large order.
for k in (8,9,10,12,15,20,24):
    for t in (1,2,3,6,9,12,16):
        for m in sorted({0,1,k//2,k-1}):
            for hub in (False,True):
                ts = [t]*(k-m)+[t+1]*m
                g = [[] for _ in range(k+1+hub)]
                def edge(u,v):
                    g[u].append(v)
                    g[v].append(u)
                z = k+1 if hub else 0
                if hub:
                    edge(0,z)
                for i,y in enumerate(ts,1):
                    edge(z,i)
                    for _ in range(y):
                        w = len(g)
                        g.append([])
                        edge(0,w)
                        edge(w,i)
                addpath(g,0,5+hub)
                test(g,("hub" if hub else "direct",k,t,m),"large support pools")

print("For a radius rise and at least one shared witness, target gap is 1/2 if old rank>=5, else 0.")
print("Certificates cover any finite multiplicities, not just searched frontier graphs.")
for k,v in stats.items():
    print(k,dict(v))
print("Scaled endpoints and penalties use denominator",Q)
for k,x in examples.items():
    print(k,x)
```
