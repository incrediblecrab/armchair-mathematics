```python
from fractions import Fraction as Q
from functools import cache
from math import prod

# Independent extraction from the defining multivariate log, in the
# squarefree quotient. Differentiate Z = exp(log Z) at one marked edge.
def direct_w(arms):
    edges = []
    for length in arms:
        v = 0
        for _ in range(length):
            u = len(edges) + 1
            edges.append((v, u))
            v = u
    s = len(edges)
    moment = []
    cumulant = [Q(0)] * (1 << s)
    for mask in range(1 << s):
        parent = list(range(s + 1))
        def root(v):
            while v != parent[v]:
                v = parent[v]
            return v
        for i, (v, u) in enumerate(edges):
            if mask >> i & 1:
                parent[root(u)] = root(v)
        sizes = {}
        for v in range(s + 1):
            r = root(v)
            sizes[r] = sizes.get(r, 0) + 1
        moment.append(Q(1, prod(sizes.values())))
        if mask:
            rest = mask ^ (mask & -mask)
            sub = rest
            val = moment[mask]
            while sub:
                val -= moment[sub] * cumulant[mask ^ sub]
                sub = (sub - 1) & rest
            cumulant[mask] = val
    return cumulant[-1]

# A connected k-edge block has moment f[k]. Deconvolve the path tails
# at the hub; the resulting three-arm weight is a third joint cumulant.
limit = 50
f = [Q(1, k + 1) for k in range(2 * limit + 4)]
g = [Q(0)]
for k in range(1, len(f)):
    g.append(f[k] - sum(g[j] * f[k-j] for j in range(1, k)))
d = [Q(1)] + [-v for v in g[1:]]
def centered_arm(a):
    return [-g[a]] + [d[a-i] for i in range(1, a+1)]

@cache
def kernel(k):
    return Q(1, k+2) - Q(1, 2*(k+1))

def tripod(a, b):
    # Integrate (h_a(t)-g_a)(h_b(t)-g_b)(t-1/2) on [0,1].
    A, B = centered_arm(a), centered_arm(b)
    return sum(x*y*kernel(i+j)
               for i, x in enumerate(A) for j, y in enumerate(B))

for m in range(3, limit + 1):
    s = 2*m + 3
    w1, w2 = tripod(m+1, m+1), tripod(2*m+1, 1)
    gap = (-1)**s * (2*g[s] + w1 - w2)
    if m == 3:
        direct = (direct_w([s]), direct_w([m+1,m+1,1]), direct_w([2*m+1,1,1]))
        assert direct == (g[s], w1, w2)
        print("direct log weights (path, first tripod, second tripod):",
              *(str(x) for x in direct))
    if m in (3, 4, 5, 10):
        print(f"m={m}, n={8*m+4}, s={s}, signed gap={gap}")
    assert w1 == w2 == g[s] - g[s-1]/2
    assert gap == -2*g[s] < 0
print("For every m=3..50 the two tripod weights equal g[s]-g[s-1]/2;",
      "the signed gap is exactly -2*g[s].")
```
