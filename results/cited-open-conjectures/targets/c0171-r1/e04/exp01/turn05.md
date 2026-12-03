```python
from collections import Counter, deque
from functools import lru_cache
from math import isqrt
import sympy as sp

# A and D stand for sqrt(t+2) and sqrt(t+1). This checks the
# factorization rationally, without asking simplify to denest radicals.
A, D, s = sp.symbols("A D s", positive=True)
increase = s*((A*A+s-2)/A - (D*D+s-2)/D)
assert sp.cancel(increase - s*(A-D)*(1-(s-2)/(A*D))) == 0
for t in range(2, 9):
    cutoff = (2+sp.sqrt((t+1)*(t+2)))**2
    print("pole multiplicity", t, "first k with R(G)<R(G-v):",
          int(sp.floor(cutoff))+1)

def graph(k, a, b):
    full = (1 << k)-1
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

def bfs(g, source, skip=frozenset()):
    d = [-1]*len(g)
    d[source] = 0
    q = deque([source])
    while q:
        u = q.popleft()
        for v in g[u]:
            if d[v]<0 and v not in skip:
                d[v] = d[u]+1
                q.append(v)
    return d

def types(g, skip=frozenset()):
    ds = [sum(v not in skip for v in ns) for ns in g]
    return Counter(tuple(sorted((ds[u],ds[v]))) for u,ns in enumerate(g)
                   if u not in skip for v in ns if u<v and v not in skip)

def exact(C):
    return sum(c/sp.sqrt(u*v) for (u,v),c in C.items())

B = 1 << 100
@lru_cache(None)
def unit(q):
    return isqrt(B*B//q)

def sign(C, integer=0):
    lo = integer*B + sum(c*unit(u*v)+min(c,0) for (u,v),c in C.items())
    hi = integer*B + sum(c*unit(u*v)+max(c,0) for (u,v),c in C.items())
    if lo > 0 or hi < 0:
        return 1 if lo > 0 else -1
    return int(sp.sign(sp.simplify(exact(C)+integer)))

def difference(C,g,S):
    out = C.copy()
    out.subtract(types(g,S))
    return out

for k,a,b in ((29,2,1),(30,2,1),(30,2,2),(40,3,2),(42,3,2),(49,3,3)):
    g,masks,ix,L,U = graph(k,a,b)
    n,m = len(g),len(masks)
    full = (1<<k)-1
    C = types(g)
    deg = list(map(len,g))
    delta,Delta = min(deg),max(deg)
    assert Delta > 4*delta and max(deg[:m]) <= 4*delta
    F = lambda t: (t*sp.sqrt(k)+k)/sp.sqrt(t+2)
    assert sp.simplify(exact(C) - sp.Rational(k*(k-4),2) - F(a) - F(b)) == 0

    # Check every farthest set by BFS. A vertex in a duplicated fiber
    # can be farthest, but can never be the unique farthest vertex.
    witnessed = set()
    for u in range(n):
        d = bfs(g,u)
        assert min(d)==0 and max(d)==k
        far = {v for v,x in enumerate(d) if x==k}
        predicted = ({ix[full^masks[u]]} if u<m else set(U) if u in L else set(L))
        assert far==predicted
        if len(far)==1:
            witnessed.update(far)
    missing = set(range(n))-witnessed
    assert missing == ((set(L) if a>1 else set()) | (set(U) if b>1 else set()))

    # All vertices are non-cut: consecutive pairs of proper-interval
    # levels form 2k-cycles overlapping in k vertices, and every pole
    # copy has k neighbors in this annulus.
    eligible = set(range(m))
    signs = []
    for S in (L,U):
        diff = difference(C,g,{S[0]})
        assert sp.simplify(exact(diff) - (F(len(S))-F(len(S)-1))) == 0
        sg = sign(diff)
        signs.append(sg)
        if sg>=0:
            eligible.update(S)

    # Delete one complementary pair well inside the degree-4 levels.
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
    assert min(ee)>=k and sign(joint)>0 and sign(C,-k)>0
    print("k,a,b", (k,a,b), "n", n, "eccentricities", {k:n},
          "unwitnessed",len(missing),"pole deletion signs",signs,
          "passes singleton filter",eligible <= witnessed,
          "edge types",sorted(C.items()),"R-r",sp.expand(exact(C)-k),
          "joint deletion gain",sp.expand(exact(joint)),
          "ecc after joint deletion",sorted(ee.items()),flush=True)
    if (k,a,b)==(30,2,1):
        print("Unwitnessed clone R(G)-R(G-v):",
              sp.expand(exact(difference(C,g,{L[0]}))),flush=True)
```
