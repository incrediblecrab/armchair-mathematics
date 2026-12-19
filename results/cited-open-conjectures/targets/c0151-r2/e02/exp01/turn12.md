```python
import itertools as it
from collections import Counter
from fractions import Fraction as F
import sympy as sp

# Test the near-equality direction suggested by the search, allowing the
# heavy mass to occupy an entire complete tripartite support, not just
# three types. Each heavy class has mass u, split in fixed proportions.
# Outside bag sizes stay fixed. R = 9 s+ / (4 n^2).
pairs = lambda k: list(it.combinations(range(k), 2))
core = [[int((i-j) % 7 not in (0, 1, 6)) for j in range(7)] for i in range(7)]
nb = [sum(a << i for i, a in enumerate(row)) for row in core]
tris = [sum(1 << i for i in q) for q in it.combinations(range(7), 3)
        if all(core[i][j] for i, j in it.combinations(q, 2))]
ok = [m for m in range(128) if all(m & q != q for q in tris)]
ind = [not any(core[i][j] and m >> i & m >> j & 1 for i, j in pairs(7))
       for m in range(128)]
for k in range(4):
    hist = Counter()
    for q in it.combinations(range(7), 3-k):
        if not all(core[i][j] for i,j in it.combinations(q, 2)):
            continue
        mandatory = sum(1 << i for i in q)
        cand = [m for m in ok if m & mandatory == mandatory]
        for extra in it.product(cand, repeat=k):
            if any(not ind[a & b] for a,b in it.combinations(extra, 2)):
                continue
            if k == 3 and extra[0] & extra[1] & extra[2]:
                continue
            cols = [nb[i] for i in q] + list(extra)
            d = [sum(c >> i & 1 for c in cols) for i in range(7)]
            assert max(d) == 2 or max(d) < 2
            hist[4*d.count(0) + 2*d.count(1)] += 1
    print("extra types in triangle, configurations, minimum adjusted core deficiency:",
          k, sum(hist.values()), min(hist), flush=True)
    assert min(hist) >= 4

# For a light vertex let a,b be the fractions of two heavy classes it
# sees. It misses the third class entirely by K4-freeness. Sample one
# independent vertex per class, so P0,P1 are the probabilities of zero,
# one neighbors in the sampled triangle.
a,b = sp.symbols("a b", nonnegative=True)
P0, P1 = (1-a)*(1-b), a*(1-b)+b*(1-a)
variance = a*(1-a)+b*(1-b)
delta = 4-(a+b)**2-sp.Rational(3,2)*variance
assert sp.expand(delta-4*P0-2*P1-(P1+(a-b)**2)/2) == 0

# Explanation of the asymptotic spectral calculation checked below.
# Divide the symmetric quotient by u; set epsilon = 1/sqrt(u). Its blocks
# are B_heavy, epsilon*C, epsilon^2*B_light. B_heavy has spectrum
# 2,-1,-1,0,... . The unit Perron vector on a type of proportion p_i
# is sqrt(p_i/3). The simple eigenvalue 2 has zero first derivative and
# second-order coefficient ||C^T v||^2/2 = H/6, where
# H = sum_j w_j (sum_h a_jh)^2. The zero eigenspace splits at first
# order as the bipartite matrix with off-diagonal block Proj_ker(B_heavy) C.
# Its squared positive energy is the squared Frobenius norm V of that
# block, namely sum_j w_j sum_h a_jh(1-a_jh). Consequently
# s+ = 4u^2 + u*(2H/3 + V) + o(u), and
# lim n(1-R) = (4W-H-3V/2)/2 = sum_light w_j*delta_j/2.
# The displayed identity for delta and the enumeration above imply this
# limit is >= 2 for ANY such support: heavy core types have deficiency
# zero, light core types have weight >= 1, and other contributions >= 0.

def triactions(m):
    return [sum(1 << ((d*i+j)%7) for i in range(7) if m>>i&1)
            for d in (-1,1) for j in range(7)]
def supports(A):
    t = len(A)
    for s in range(1,1<<t):
        rem = [i for i in range(t) if s>>i&1]
        parts = []
        while rem and len(parts)<3:
            h = [j for j in rem if not A[rem[0]][j]]
            if any(A[i][j] for i,j in it.combinations(h,2)):
                break
            rem = [i for i in rem if i not in h]
            if any(not A[i][j] for i in h for j in rem):
                break
            parts.append(h)
        if len(parts)==3 and not rem:
            yield parts

def data(A,parts):
    light = sorted(set(range(len(A)))-set(it.chain.from_iterable(parts)))
    H = V = F(0)
    for j in light:
        z = [F(sum(A[i][j] for i in h),len(h)) for h in parts]
        assert min(z)==0
        H += sum(z)**2
        V += sum(x*(1-x) for x in z)
    return light,H,V,(4*len(light)-H-F(3,2)*V)/2

def charcheck(A,parts):
    # Independent exact test of BOTH spectral scales, directly from the
    # paper's adjacency matrix quotient. No numerical eigendecomposition.
    light,H,V,coef = data(A,parts)
    t = len(A)
    x,u,y = sp.symbols("x u y")
    w = [sp.Integer(1)]*t
    for h in parts:
        for i in h:
            w[i] = u/len(h)
    P = sp.Poly((sp.Matrix(A)*sp.diag(*w)).charpoly(x).as_expr(), x,u)
    # [u^(t-1)] P(2u+y,u) isolates the Perron correction.
    top = 0
    from math import comb
    for (i,j),c in P.terms():
        z = t-1-j
        if 0<=z<=i:
            top += c*comb(i,z)*2**z*y**(i-z)
    assert sp.expand(top-9*2**(t-3)*(y-sp.Rational(H)/6)) == 0
    # Highest degree in v of P(v*y,v^2) gives the medium eigenvalues.
    assert max(i+2*j for (i,j),c in P.terms())==t+3
    middle = sp.Poly(sum(c*y**i for (i,j),c in P.terms() if i+2*j==t+3),y)
    assert middle.LC()==-2 and middle.degree()==t-3
    assert all((i-(t-3))%2==0 for (i,),c in middle.terms())
    assert middle.nth(t-5)==2*sp.Rational(V)
    return coef

reps = sorted({min(triactions(m)) for m in ok})
counts = Counter()
minimum = mixed_min = None
checks = 0
for m in reps:
    A = [r+[m>>i&1] for i,r in enumerate(core)] + [[m>>i&1 for i in range(7)]+[0]]
    samples = []
    for parts in supports(A):
        light,H,V,c = data(A,parts)
        counts["supports"] += 1
        counts["equal_to_2"] += c==2
        minimum = c if minimum is None else min(minimum,c)
        if V:
            counts["nonzero_variance"] += 1
            mixed_min = c if mixed_min is None else min(mixed_min,c)
            samples.append((c,parts))
        assert c>=2
    if samples:
        for _,parts in (min(samples),max(samples)):
            charcheck(A,parts)
            checks += 1
print("eight types, equal shares within each heavy class, unit light bags:",
      dict(counts),"minimum exact limit:",minimum,
      "minimum with genuine within-class variation:",mixed_min,
      "independent exact characteristic-polynomial scale checks:",checks,flush=True)
```
