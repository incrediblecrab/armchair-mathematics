```python
from functools import cache
from fractions import Fraction
from itertools import combinations
import numpy as np
import sympy as sp

q, t, lam = sp.symbols("q t lambda", positive=True)
N, K1, K2, K3 = K = sp.symbols("N K1 K2 K3")
b = q**2 * (q+1) * (2*q**2+q+1)

@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return 0
    if k in (0, n):
        return 1
    return sp.expand(gaussian(n-1, k-1) + q**k * gaussian(n-1, k))

def sub(T):
    return (U for k in range(len(T)+1) for U in combinations(T, k))

def flags(n, T):
    ans = 1
    for d in reversed(T):
        ans *= gaussian(n, d)
        n = d
    return ans

def gamma(r, f):
    I = tuple(range(1, r))
    ans = 0
    for S in sub(I[:-1]):
        if any(j+1 in S for j in S):
            continue
        T = tuple(j for j in I if j not in S)
        ans += t**len(S) * sum((-1)**(len(T)-len(U))*f(U) for U in sub(T))
    return sp.Poly(ans, t)

P = [None] + [gamma(r, lambda U: flags(r, U)).as_expr() for r in range(1, 5)]
print("Projective gamma polynomials, ranks 1..4:", [sp.collect(p, t) for p in P[1:]])

# Independent flag count: split at the first flat meeting the affine set.
# If its rank is h, it is an occupied coset of an (h-1)-space.
@cache
def restricted_flags(T):
    return flags(4, T) + sum(
        K[h-1] * flags(h-1, tuple(j for j in T if j < h))
        * flags(5-h, tuple(j-h for j in T if j > h))
        for h in T
    )

G = gamma(5, restricted_flags)
A, B, C = (G.nth(i) for i in range(3))
deletion = N*P[4] + t*sum(K[d]*P[d]*P[4-d] for d in (1, 2, 3))
assert sp.expand(G.as_expr()-deletion) == 0
u, v, w = N*b, q**3*(K1+K3), q**2*K2
bound = q**2/(2*q**2+q+1)
assert sp.expand(A-N*q**6) == sp.expand(B-u-v-w) == sp.expand(C-(q**2+q)*(K1+K3)) == 0
assert sp.cancel(A*C-bound*u*v) == 0
assert sp.expand(B**2-4*u*v - ((u-v)**2+2*w*(u+v)+w**2)) == 0
print("Independent flag/deletion identity and discriminant bound verified symbolically.")

slab = {N: lam*q**4}
for d in (1, 2, 3):
    inside = gaussian(3, d)
    slab[K[d]] = inside*lam*q*q**(3-d) + (gaussian(4, d)-inside)*q**(4-d)
abc = [sp.Poly(p.subs(slab), q) for p in (A, B, C)]
print("Slab (degree in q, leading coefficient):", [(p.degree(), p.LC()) for p in abc])
R = sp.factor(4*abc[0].as_expr()*abc[2].as_expr()/abc[1].as_expr()**2)
print("Slab limiting R:", sp.limit(R, q, sp.oo))
half = sp.factor(R.subs(lam, sp.Rational(1, 2)))
print("Trace-zero R(q):", half)
print("Leading gap q*(1/2-R):", sp.limit(q*(sp.Rational(1, 2)-half), q, sp.oo))

def spans(points):
    layers = [{frozenset({0})}]
    while True:
        nxt = {W.union(a ^ p for a in W) for W in layers[-1] for p in points if p not in W}
        if not nxt:
            return layers
        layers.append(nxt)

# Exhaust all nonempty binary affine subsets; point a is bit a of the mask.
directions = spans(range(1, 16))
masks = np.arange(65536, dtype=np.int64)
kd = []
for d in (1, 2, 3):
    occupied = np.zeros_like(masks)
    for W in directions[d]:
        cosets = {sum(1 << (a ^ p) for a in W) for p in range(16)}
        for mask in cosets:
            occupied += (masks & mask) != 0
    kd.append(occupied)
n = np.array([i.bit_count() for i in range(65536)], dtype=np.int64)
aa, bb, cc = 64*n, 132*n + 8*(kd[0]+kd[2]) + 4*kd[1], 6*(kd[0]+kd[2])
ratios = [Fraction(int(4*aa[i]*cc[i]), int(bb[i]**2)) for i in range(1, 65536)]
hi = max(ratios)
i = 1 + ratios.index(hi)
print("Binary exhaustive: count, min R, max R, multiplicity of max, first maximizing mask, gamma:",
      len(ratios), min(ratios), hi, ratios.count(hi), hex(i), tuple(map(int, (aa[i], bb[i], cc[i]))))

# Direct Definitions 2.4, 2.8, 3.1 inversion for the binary half-slab.
# Generate spans using only represented points, hence one span per actual flat.
layers = spans(tuple(range(1, 16)) + tuple(range(16, 24)))
F = [W for layer in layers for W in layer]
rk = [r for r, layer in enumerate(layers) for W in layer]
mu, H = [], []
for j, W in enumerate(F):
    lower = [i for i in range(j) if F[i] < W]
    col = {j: 1}
    h = [0]*rk[j] if j else [1]
    for i in lower:
        d = rk[j]-rk[i]
        c = [0]*(d+1)
        for k in lower:
            if i in mu[k]:
                c[rk[k]-rk[i]] += mu[k][i]
        col[i] = c[d] = -sum(c)
        quot = 0
        for ell in range(d):
            quot -= (-1)**d * c[ell]
            for m, z in enumerate(H[i]):
                h[m+ell] += z*quot
    mu.append(col)
    H.append(h)
a, b1, c = map(int, (aa[255], bb[255], cc[255]))
assert H[-1] == [a, 4*a+b1, 6*a+2*b1+c, 4*a+b1, a]
assert ratios[254] == half.subs(q, 2)
print("Binary half-slab: flat counts, gamma, H* ascending, R:",
      list(map(len, layers)), (a, b1, c), H[-1], ratios[254])
```
