```python
from collections import Counter, deque
from functools import lru_cache
from math import isqrt
import sympy as sp

# Duplicate each pole of the cyclic-interval graph independently.
# False twins preserve distances to other fibers but can destroy unique
# witnesses exactly where singleton deletion increases the Randic index.
def make(k, a, b):
    full = (1 << k) - 1
    masks = []
    for i in range(k):
        x = 0
        for j in range(k-1):
            x |= 1 << ((i+j) % k)
            masks.append(x)
    ix = {x:i for i,x in enumerate(masks)}
    m = len(masks)
    L = list(range(m, m+a))
    U = list(range(m+a, m+a+b))
    g = [[] for _ in range(m+a+b)]
    def edge(u,v):
        g[u].append(v)
        g[v].append(u)
    for u,x in enumerate(masks):
        for j in range(k):
            y = x ^ (1 << j)
            if y == 0:
                for v in L:
                    edge(u,v)
            elif y == full:
                for v in U:
                    edge(u,v)
            elif y > x and y in ix:
                edge(u,ix[y])
    return g,masks,ix,L,U

def bfs(g, source, skip=()):
    d = [-1]*len(g)
    d[source] = 0
    q = deque([source])
    while q:
        u = q.popleft()
        for v in g[u]:
            if d[v] < 0 and v not in skip:
                d[v] = d[u]+1
                q.append(v)
    return d

def types(g, skip=()):
    ds = [sum(v not in skip for v in ns) for ns in g]
    return Counter(tuple(sorted((ds[u],ds[v]))) for u,ns in enumerate(g)
                   if u not in skip for v in ns if u<v and v not in skip)

def exact(C):
    return sum(c/sp.sqrt(u*v) for (u,v),c in C.items())

B = 1 << 100
@lru_cache(None)
def unit(q):
    return isqrt(B*B//q)
def sign(C):
    lo = sum(c*unit(u*v)+min(c,0) for (u,v),c in C.items())
    hi = sum(c*unit(u*v)+max(c,0) for (u,v),c in C.items())
    if lo > 0 or hi < 0:
        return 1 if lo > 0 else -1
    return int(sp.sign(sp.simplify(exact(C))))

def difference(C,g,S):
    out = C.copy()
    out.subtract(types(g,S))
    return out

# Apart from the edges between two interior levels, a pole of
# multiplicity t contributes F(t) = (t sqrt(k)+k)/sqrt(t+2).
# The exact one-clone deletion switches sign at
# sqrt(k) = 2 + sqrt((t+1)(t+2)).
s,t = sp.symbols("s t", positive=True)
F = lambda t: s*(t+s)/sp.sqrt(t+2)
fac = s*(sp.sqrt(t+2)-sp.sqrt(t+1))*(1-(s-2)/sp.sqrt((t+1)*(t+2)))
assert sp.simplify(sp.expand_power_base(F(t)-F(t-1)-fac,force=True)) == 0
for mult in range(2,9):
    thresh = (2+sp.sqrt((mult+1)*(mult+2)))**2
    print("multiplicity",mult,"first integer k with negative clone deletion:",
          int(sp.floor(thresh))+1)

for k,a,b in ((29,2,1),(30,2,1),(30,2,2),(40,3,2),(42,3,2),(49,3,3)):
    g,masks,ix,L,U = make(k,a,b)
    n = len(g)
    m = len(masks)
    full = (1<<k)-1
    C = types(g)
    deg = list(map(len,g))
    delta,Delta = min(deg),max(deg)
    assert Delta > 4*delta
    witness = set()
    for u in range(n):
        d = bfs(g,u)
        assert min(d)==0 and max(d)==k
        far = {v for v,x in enumerate(d) if x==k}
        pred = ({ix[full^masks[u]]} if u<m else set(U) if u in L else set(L))
        assert far==pred
        if len(far)==1:
            witness.update(far)
    assert set(range(n))-witness == (set(L) if a>1 else set()) | (set(U) if b>1 else set())
    # All proper intervals meet the singleton degree bound. Clone
    # permutations preserve edges, so test one representative per pole.
    assert max(deg[:m]) <= 4*delta
    passed = True
    signs = []
    for S in (L,U):
        diff = difference(C,g,{S[0]})
        sg = sign(diff)
        signs.append(sg)
        if len(S)>1:
            assert sp.simplify(exact(diff) -
                   (F(t)-F(t-1)).subs({t:len(S),s:sp.sqrt(k)}))==0
        if sg>=0 and S[0] not in witness:
            passed = False

    # Delete one mutual pair of proper intervals, with their local
    # neighborhoods entirely within the degree-four part. Every
    # remaining vertex retains a farthest vertex, including all clones.
    i = ix[(1<<(k//2))-1]
    j = ix[full^masks[i]]
    S = {i,j}
    joint = difference(C,g,S)
    assert sp.simplify(exact(joint)-(8-4*sp.sqrt(3)))==0
    ee = Counter()
    for u in range(n):
        if u not in S:
            d = bfs(g,u,S)
            assert d.count(-1)==2
            ee[max(d)] += 1
    assert min(ee)>=k and sign(joint)>0
    gap = sp.expand(exact(C)-k)
    assert gap.is_positive
    print("k,a,b =", (k,a,b), "n =",n,"ecc all =",k,
          "unwitnessed =",n-len(witness),"clone deletion signs =",signs,
          "passes singleton filter =",passed,"exact R-r =",gap,
          "joint deletion gain =",sp.expand(exact(joint)),
          "ecc after joint deletion =",sorted(ee.items()),flush=True)
    if (k,a,b)==(30,2,1):
        print("Smallest one-duplicated-pole survivor in this family:",
              "edge degree types =",sorted(C.items()),
              "unwitnessed-clone R(G)-R(G-v) =",
              sp.expand(exact(difference(C,g,{L[0]}))),flush=True)
```
