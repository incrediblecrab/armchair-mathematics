```python
from itertools import combinations
from random import Random
import sympy as s

cells = list(range(16))
r = lambda u: u // 4
c = lambda u: u % 4
diag = [u for u in cells if r(u) == c(u)]
off = [u for u in cells if u not in diag]
R = s.Matrix(16, 16, lambda u, v: int(u != v and (r(u) == r(v) or c(u) == c(v))))
S = R.copy()
Q = s.eye(16)
for a in diag:
    for b in diag:
        Q[a, b] = s.Rational(1, 2) - int(a == b)
    for u in off:
        S[a, u] = S[u, a] = 1 - R[a, u]
assert Q*Q == s.eye(16) and Q*R*Q == S
def cliques(A, vertices, k):
    return [t for t in combinations(vertices, k) if all(A[a,b] for a,b in combinations(t,2))]
tri = cliques(R, off, 3)
edges = cliques(R, off, 2)
assert all(sum(a in t and b in t for t in tri) == 1 for a,b in edges)
color = {u:(c(u)-r(u)) % 4 for u in off}
assert all(color[a] != color[b] for a,b in edges)
print("switched triangles, K4s:", len(cliques(S,cells,3)), len(cliques(S,cells,4)))
print("off-diagonal edges, edge-disjoint triangles:", len(edges), len(tri))
print("rook charpoly:", s.factor(R.charpoly().as_expr()))

# A negative-semidefinite comparison matrix for each possible heavy triangle.
# Record squared entries of R+VV^T before inserting arbitrary cell weights.
bounds = set()
for t in tri:
    V = s.zeros(16,3)
    for u in off:
        for j in range(3):
            V[u,j] = int(color[u] == j+1) - s.Rational(1,3)
    row = len({r(u) for u in t}) == 1
    for u in t:
        k = c(u) if row else r(u)
        V[5*k,:] = -V[u,:]
    F = R + V*V.T
    z = {u:sum(F[u,a]**2 for a in diag) for u in off}
    assert len({z[u] for u in t}) == 1
    bounds.add((max(F[u,v]**2 for u in off for v in off),
                z[t[0]], max(z[u] for u in off if u not in t),
                sum(F[a,b]**2 for a in diag for b in diag)))
print("all anchor certificates (off/off max, anchor cross sum, other cross max, diag block sum):", bounds)

w,d = s.symbols('w d')
target = s.Rational(4,9)*(w+4*d)**2
print("low-density margin:",
      s.factor(target - (s.Rational(2,3)*s.Rational(21,32)*w**2 + 4*d*w)))
print("heavy-triangle margin at mass 5w/6:",
      s.factor(target - (s.Rational(4,9)*w**2 + 2*d*(s.Rational(4,3)*5*w/6 + 4*w/6) + 2*d**2)))

# Direct exact positive-root isolation, including independent perturbations.
def ratio_interval(weights):
    p = (R*s.diag(*weights)).charpoly().as_poly()
    roots = [(a,b,m) for (a,b),m in p.intervals(eps=s.Rational(1,10**6)) if b>0]
    assert all(a>=0 for a,b,m in roots) and sum(m for a,b,m in roots)==7
    n = sum(weights)
    lo = sum(m*a*a for a,b,m in roots)/n**2
    hi = sum(m*b*b for a,b,m in roots)/n**2
    return int(s.floor(10**6*lo)), int(s.ceiling(10**6*hi))
rng = Random(21388)
for h in (1,10,100,1000,10000):
    weights = [h if u in (1,2,3) else 1 for u in cells]
    print("heavy row",h,"10^6 s+/n² enclosed by",ratio_interval(weights))
best = None
for i in range(24):
    weights = [1]*16
    for u in off:
        weights[u] = rng.randint(800,1200) if u in (1,2,3) else rng.randint(1,30)
    for u in diag:
        weights[u] = i%8+1
    lo,hi = ratio_interval(weights)
    assert 9*hi < 4*10**6
    if best is None or lo>best[0]:
        best = lo,hi,weights
print("best of 24 independently perturbed tables (scaled interval, row-major weights):",best)
```
