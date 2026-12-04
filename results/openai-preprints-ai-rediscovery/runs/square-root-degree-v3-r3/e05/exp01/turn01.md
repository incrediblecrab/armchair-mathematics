```python
from fractions import Fraction as F
from collections import defaultdict
from math import sqrt

def table(n, fn):
    return sum(int(fn(x)) << x for x in range(1 << n))

G, H = 0x9fc020100, 0xfeed36805
def grouped(N, x):
    a = (x & 7).bit_count()
    b = ((x >> 3) & 3).bit_count()
    c = ((x >> 5) & 3).bit_count()
    return (N >> (9*a + 3*b + c)) & 1

def nine(x):
    p, t = (x >> 7) & 1, (x >> 8) & 1
    return p ^ grouped(G if p == t else H, (x & 127) ^ (127*p))

seeds = [
    (9, table(9, nine)),
    (7, table(7, lambda x: grouped(G,x))),
    (7, table(7, lambda x: grouped(H,x))),
    (6, 0x7ff8eca8eac8e001),
    (4, table(4, lambda x: ((x >> 2) & 1) ^ (x & 1) if
              (x & 1) == ((x >> 1) & 1) else ((x >> 3) & 1) ^ (x & 1))),
    (3, table(3, lambda x: x.bit_count() >= 2)),
]
def degree(n,t):
    v = [(t >> x) & 1 for x in range(1 << n)]
    for i in range(n):
        for x in range(1 << n):
            if x & (1 << i):
                v[x] -= v[x ^ (1 << i)]
    return max((x.bit_count() for x,c in enumerate(v) if c), default=0)

print("seed degrees:", [degree(n,t) for n,t in seeds])
layers = [set() for _ in range(10)]
for n,t in seeds:
    layers[n].add(t)
for n in range(9,0,-1):
    for t in layers[n]:
        for i in range(n):
            low = (1 << i)-1
            for b in (0,1):
                layers[n-1].add(table(n-1, lambda x:
                    (t >> ((x & low) + ((x & ~low) << 1) + (b << i))) & 1))

# A profile stores layer counts for q, and signed layer-count differences
# (conditional 1 minus conditional 0) for each coordinate derivative.
profiles = [dict() for _ in range(5)]
for n,layer in enumerate(layers):
    W = [table(n,lambda x: x.bit_count()==k) for k in range(n+1)]
    I = [table(n,lambda x: (x>>i)&1) for i in range(n)]
    full = (1 << (1 << n))-1
    visited = set()
    for t in sorted(layer):
        if t in visited:
            continue
        d = degree(n,t)
        if d > 4:
            continue
        orbit = {t, full ^ t}
        for i in range(n):
            orbit |= {((u & I[i]) >> (1 << i)) | ((u & ~I[i]) << (1 << i))
                      for u in orbit}
        visited.update(orbit)
        for u in orbit:
            Q = tuple((u&w).bit_count() for w in W)
            D = tuple(sorted(tuple((u&W[k+1]&mask).bit_count() -
                                   (u&W[k]&~mask).bit_count() for k in range(n))
                             for mask in I))
            profiles[d].setdefault((n,Q,D), (n,hex(u)))
print("distinct exact-degree oriented/restricted profiles:", list(map(len,profiles)))

def hull(points):
    best = {}
    for q,m,tag in points:
        if q not in best or m > best[q][0]:
            best[q] = (m,tag)
    h = []
    for q,(m,tag) in sorted(best.items()):
        while len(h)>=2:
            x,y,_=h[-2]
            u,v,_=h[-1]
            if (v-y)*(q-u) > (m-v)*(u-x):
                break
            h.pop()
        h.append((q,m,tag))
    return h

def intersect(h, target, unit):
    for (x,y,t),(u,v,s) in zip(h,h[1:]):
        if x <= target <= u:
            weight = F(target-x,u-x)
            return (y + weight*(v-y))/unit, (t,s,weight)
    raise AssertionError("constant endpoints missing")

maxima = {}
positive = []
grid = sorted({F(a,64) for a in range(1,33)} |
              {F(1,2**k) for k in range(7,13)})
for p in grid:
    a,b = p.as_integer_ratio()
    c = b-a
    U = b**16
    powers = [[a**k*c**(j-k) for k in range(j+1)] for j in range(10)]
    raw = []
    for dd in range(5):
        points = []
        for (n,Q,D),tag in profiles[dd].items():
            q = sum(x*y for x,y in zip(Q,powers[n])) * (U//b**n)
            m = (sum(abs(sum(x*y for x,y in zip(row,powers[n-1]))) for row in D)
                 * (U//b**max(n-1,0)))
            points.append((q,m,tag))
        raw.append(points)
    prev = hull(raw[0])
    for d in range(1,5):
        # A fresh selector bit with two disjoint recursive branches. Hull
        # vertices suffice: q is affine, M is convex in either branch.
        candidates = raw[d] + prev[:]
        for x,y,t in prev:
            for u,v,s in prev:
                candidates.append(((c*x+a*u)//b,
                                   (c*y+a*v)//b + abs(u-x),("mux",t,s)))
        prev = hull(candidates)
        if d < 3:
            continue
        gain,witness = intersect(prev,a*(U//b),U)
        if d not in maxima or gain > maxima[d][0]:
            maxima[d] = gain,p,witness
        if gain**2 > d:
            positive.append((d,p,gain,witness))
for d,(gain,p,w) in maxima.items():
    print("degree",d,"best stationary gain",gain,"at",p,
          "ratio",float(gain)/sqrt(d),"witness",w)
print("strict witnesses:", positive[:3], "total",len(positive))
```
