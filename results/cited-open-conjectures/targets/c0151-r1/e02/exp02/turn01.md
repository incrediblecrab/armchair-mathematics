```python
from itertools import combinations
import sympy as S

t, b, z, h = S.symbols("t b z h", positive=True)
x = S.symbols("x1:4")
pairs = list(combinations(range(1, 8), 2))
groups = [(1, 2), (3, 4), (5, 6)]
N = len(pairs)
B = S.Matrix(N, N, lambda i, j: int(set(pairs[i]).isdisjoint(pairs[j])))
U = S.Matrix(7, N, lambda i, j: int(i + 1 in pairs[j]))

w, cross = [], []
L = S.zeros(3, N)
for j, p in enumerate(pairs):
    touched = [k for k, g in enumerate(groups) if set(p).intersection(g)]
    cross.append(len(touched) == 2)
    if cross[-1]:
        k, = set(range(3)) - set(touched)
        L[k, j] = -1
        w.append(z)
    else:
        k, = touched
        L[k, j] = 1
        a, c = groups[k]
        w.append(t - (k+1)*b if p == (a, c) else
                 x[k] if p == (a, 7) else (k+1)*b - x[k])

n = S.expand(sum(w))
target = S.Rational(4, 9)*n**2
edges = [0, 0, 0]
for i, j in combinations(range(N), 2):
    if B[i, j]:
        edges[cross[i] + cross[j]] += w[i]*w[j]
mF, mFX, mX = map(S.expand, edges)
print("n; edges inside F, between F and X, inside X:", n, mF, mFX, mX)
print("base triangles and 4-cliques:", [
    sum(all(B[i,j] for i,j in combinations(c, 2))
        for c in combinations(range(N), k)) for k in (3, 4)])
print("deletion bound on D:", S.expand(4*mF/3 + 2*(mFX + mX) - target))

# Exact weighted Frobenius certificates: both corrections are PSD Gram matrices.
def frob2(C):
    return S.expand(sum(w[i]*w[j]*C[i,j]**2 for i in range(N) for j in range(N)))

C1 = B + L.T*(S.eye(3) - S.ones(3)/3)*L
D1 = S.expand(frob2(C1) - target)
C2 = B + U.T*(S.eye(7) - S.ones(7)/7)*U
assert C2 == S.eye(N) + 3*S.ones(N)/7
sum2 = sum(v**2 for v in w)
assert S.expand(frob2(C2) - 9*n**2/49 - 13*sum2/7) == 0
cap = sum((t-i*b)**2 + (i*b)**2 for i in (1,2,3)) + 12*z**2
assert S.expand(cap - sum2 - 2*sum(x[i]*((i+1)*b-x[i]) for i in range(3))) == 0

# D1 is convex in z. Above the cut, n^2-8*cap is increasing in z.
cut = t/2 - b
print("signed Gram bound D1:", D1)
print("coefficient of z^2; D1 at 0 and cut (t=3b+h):",
      D1.coeff(z,2), D1.subs(z,0), S.expand(D1.subs(z,cut).subs(t,3*b+h)))
slack = S.expand(n**2 - 8*cap)
print("incidence slack derivative; slack at cut (t=3b+h):",
      S.diff(slack,z), S.expand(slack.subs(z,cut).subs(t,3*b+h)))
print("incidence bound on s+/n^2 above cut:", S.Rational(9,49) + S.Rational(13,56))

# A Rayleigh lower bound and the signed Gram upper bound test L independently.
ray = (2*mF + mFX + mX/2)/(3*t + 3*z)
print("fixed b,z: limits of lower and upper bounds on D/t:",
      S.limit((ray**2-target)/t, t, S.oo), S.limit(D1/t, t, S.oo))

# Direct spectral checks, with multiplicities and rational root isolation.
for tv, zv in [(10, 1), (10, 2), (10, 3), (3000, 1)]:
    sub = {t: tv, b: 3, z: zv, **dict(zip(x, (1, 2, 4)))}
    W = S.diag(*(v.subs(sub) for v in w))
    boxes = (B*W).charpoly().as_poly().intervals(eps=S.Rational(1, 10**8))
    assert sum(m for _, m in boxes) == N and all(l*r > 0 for (l,r),m in boxes)
    pos = [(l,r,m) for (l,r),m in boxes if l > 0]
    lo = sum(m*l*l for l,r,m in pos) - target.subs(sub)
    hi = sum(m*r*r for l,r,m in pos) - target.subs(sub)
    print("(t,b,z), n, positive roots, enclosing integer bounds on D:",
          (tv,3,zv), n.subs(sub), sum(m for l,r,m in pos), (S.floor(lo), S.ceiling(hi)))
```
