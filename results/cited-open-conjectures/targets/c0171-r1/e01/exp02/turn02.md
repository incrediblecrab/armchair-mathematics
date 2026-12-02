```python
from collections import Counter, deque
from functools import cache
from math import isqrt
import sympy as sp

# Certify a degree range for ALL overlays and ALL stretches, not just
# enumerated permutations. C is the stretched identity antipodal cycle.
# It is isometric: every arc of at most half its length flips distinct bits.
# For |C| >= 8, an outside vertex has at most two neighbors on C, since
# three cycle vertices cannot be pairwise at cycle distance two.
#
# A cycle edge of endpoint degrees a,b contributes at least
# (sqrt(2/a) + sqrt(2/b) - 1)/2. Thus each cycle vertex of degree a>2
# needs at most 1-sqrt(2/a) more, or c(a)=1/(sqrt(a)*(sqrt(a)+sqrt(2)))
# per incident noncycle edge. At an outside vertex of degree b the unpaid
# amount per crossing edge is max(0,c(a)-1/sqrt(a*b)), largest at a=3
# whenever positive. Assign each outside endpoint half of every outside-
# outside edge. If the maximum degree is D, it suffices for b>=10 that
# (b-2)/sqrt(D) + 4/sqrt(3) - 4*sqrt(b) + 4*sqrt(2*b/3) >= 0.

@cache
def root_bounds(n, bits):
    x = n << (2*bits)
    h = isqrt(x)
    return h, h + (h*h != x)

def reserve_sign(D, b):
    # Multiply the displayed expression by 3*sqrt(D), which is positive.
    terms = [(1, 3*(b-2)), (3*D, 4), (b*D, -12), (6*b*D, 4)]
    for bits in (40, 100):
        lo = hi = 0
        for n, c in terms:
            l, h = root_bounds(n, bits)
            lo += c*(l if c > 0 else h)
            hi += c*(h if c > 0 else l)
        if lo > 0: return 1
        if hi < 0: return -1
    return int(sp.sign(sum(c*sp.sqrt(n) for n,c in terms)))

D = 10
while all(reserve_sign(D,b) >= 0 for b in range(10,D+1)):
    D += 1
print("universal degree certificate: D <=", D-1,
      "; first failed sufficient bound at D =", D,
      "outside degrees", [b for b in range(10,D+1) if reserve_sign(D,b)<0],
      flush=True)

# Deliberately exceed that degree range while making one A_i approach -1.
# d=2k+1, pi=(1 ... k)(k+2 ... 2k+1), t=k; the middle coordinate is fixed.
def stress(k):
    d = 2*k+1
    full = (1 << d)-1
    E = [set() for _ in range(d)]
    for j in range(k):
        q = [(j+i)%k for i in range(k)]
        v = 0
        for i in q + [k] + [k+1+h for h in q]:
            w = v | (1 << i)
            E[i].update((v, full ^ w))  # lower endpoints
            v = w
    deg = Counter()
    for i, group in enumerate(E):
        h = 1 << i
        for v in group:
            deg[v] += 1
            deg[v|h] += 1

    @cache
    def delta(shape):
        z = -sp.S.One
        for a,b,n in shape:
            z += n*(1/sp.sqrt(2*a) + 1/sp.sqrt(2*b) - 1/sp.sqrt(a*b))
        return sp.simplify(z)

    changes = []
    for i, group in enumerate(E):
        h = 1 << i
        pairs = Counter(tuple(sorted((deg[v],deg[v|h]))) for v in group)
        changes.append(delta(tuple(sorted((a,b,n) for (a,b),n in pairs.items()))))
    neg = [i for i,z in enumerate(changes) if sp.sign(z) == -1]
    assert neg == [k] and all(z == k-1 for i,z in enumerate(changes) if i!=k)

    # Rebuild the optimized graph in the expanded cube. The two middle
    # edges use opposite bit expansion orders, so complementation persists.
    H = {}
    def edge(u,v):
        assert (u^v).bit_count() == 1
        H.setdefault(u, []).append(v)
        H.setdefault(v, []).append(u)
    extra = 1 << d
    for i, group in enumerate(E):
        h = 1 << i
        for v in group:
            w = v|h
            u = v | (extra if v & (1<<k) else 0)
            z = w | (extra if w & (1<<k) else 0)
            if i != k:
                edge(u,z)
            else:
                y = u | (h if v < (full^w) else extra)
                edge(u,y)
                edge(y,z)

    mask = (extra<<1)-1
    assert all((u^mask) in H for u in H)
    dist = {0:0}
    queue = deque([0])
    while queue:
        u = queue.popleft()
        for v in H[u]:
            if v not in dist:
                dist[v] = dist[u]+1
                queue.append(v)
    # Every vertex has an antipode at Hamming distance d+1; BFS supplies
    # the matching upper bound for the eccentricity of zero.
    assert len(dist)==len(H) and max(dist.values())==d+1
    prod = Counter(len(adj)*len(H[v]) for u,adj in H.items() for v in adj if u<v)
    gap = sp.simplify(sum(n/sp.sqrt(p) for p,n in prod.items())-(d+1))
    print("k", k, "maxdeg", max(deg.values()), "negative A", changes[k],
          "rad", d+1, "products", dict(sorted(prod.items())), "optimized gap", gap,
          flush=True)

for k in (2, 16, 160, 256):
    stress(k)
```
