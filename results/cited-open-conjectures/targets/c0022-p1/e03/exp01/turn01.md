```python
from collections import Counter, deque
from itertools import combinations
import sympy as sp

# Build the q=2 graph from all 2-spaces and their orthogonal complements.
def mask(vectors):
    return sum(1 << v for v in vectors)

lines = sorted({mask((0, a, b, a ^ b)) for a, b in combinations(range(1, 32), 2)})
planes = []
for L in lines:
    basis = [v for v in range(1, 32) if L >> v & 1][:2]
    planes.append(mask(v for v in range(32)
                       if all((v & a).bit_count() % 2 == 0 for a in basis)))
n = len(lines)
adj = [[] for _ in range(2*n)]
for i, L in enumerate(lines):
    for j, P in enumerate(planes, n):
        if L & P == L:
            adj[i].append(j)
            adj[j].append(i)

profiles = set()
for root in range(2*n):
    dist = {root: 0}
    queue = deque([root])
    while queue:
        v = queue.popleft()
        for u in adj[v]:
            if u not in dist:
                dist[u] = dist[v] + 1
                queue.append(u)
    assert len(dist) == 2*n
    shell_counts = Counter(dist.values())
    rows = [set() for _ in range(max(dist.values())+1)]
    for v, i in dist.items():
        counts = Counter(dist[u]-i for u in adj[v])
        rows[i].add(tuple(counts[j] for j in (-1, 0, 1)))
    assert all(len(row) == 1 for row in rows)
    profiles.add((tuple(shell_counts[i] for i in range(len(rows))),
                  tuple(next(iter(row)) for row in rows)))
assert len(profiles) == 1
print("q=2 vertices, shells, (c,a,b) by shell:", 2*n, *profiles.pop())

# Over any F_q, shells 0,2,4 are 2-spaces meeting the root 2-space
# in dimensions 2,1,0; shells 1,3,5 are 3-spaces with those same dimensions.
t, z, h = sp.symbols("t z h", positive=True)
q = t**2
A, B = q+1, q**2+q+1
N = q**4+q**3+q**2+q+1
c = [0, 1, 1, A, A, B]
b = [B-ci for ci in c]
p0, p1 = 1, z
for i in range(1, 6):
    p0, p1 = p1, sp.expand(z*p1-b[i-1]*c[i]*p0)
assert sp.expand(p1-(z**2-B**2)*(z**2-q*A**2)*(z**2-q**2)) == 0
print("shell characteristic polynomial: (z^2-B^2)(z^2-q*A^2)(z^2-q^2)")

theta = t*A
u = [sp.Integer(1), theta/B]
for i in range(1, 5):
    u.append(sp.factor((theta*u[i]-c[i]*u[i-1])/b[i]))
assert sp.cancel(theta*u[5]-c[5]*u[4]) == 0
x, w = theta/B, t**-5
assert all(sp.cancel(a-bb) == 0 for a, bb in
           zip(u[3:], (w*(N/(A*B)-1), -w*x, -w)))
X = sp.factor((u[4]-u[5])/(1-u[5]))
Y = sp.factor((u[3]-u[4])/(1-u[5]))
print("X, Y:", X, Y)
print("limits t^5 X, t^3 Y:", sp.limit(t**5*X,t,sp.oo), sp.limit(t**3*Y,t,sp.oo))

R = [sp.factor(i*i*(1-u[1])/(1-u[i])) for i in (3,4,5)]
print("R3, R4, R5 (t=sqrt(q)):", *R, sep="\n")
print("q=4 scores:", tuple(r.subs(t,2) for r in R))
for i, (lo, hi) in enumerate(zip(R, R[1:]), 3):
    num, den = sp.fraction(sp.cancel(hi-lo))
    shifted = [sp.Poly(p.subs(t,1+h),h) for p in (num, den)]
    assert all(all(a >= 0 for a in p.all_coeffs()) and p.eval(0)>0 for p in shifted)
    print(f"R{i+1}-R{i}: numerator and denominator have nonnegative coefficients"
          f" in h=t-1; constant terms {tuple(p.eval(0) for p in shifted)}")
```
