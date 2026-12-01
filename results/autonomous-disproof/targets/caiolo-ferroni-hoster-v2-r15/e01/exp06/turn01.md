```python
from itertools import product
from functools import cache
from math import comb, prod
import numpy as np

I = range(4)
h = [6 if J == 12 else (0, 3, 5, 7, 7)[J.bit_count()] for J in range(16)]
assert all(h[J] + h[K] >= h[J & K] + h[J | K] for J, K in product(range(16), repeat=2))

@cache
def rank(u):
    return min(h[J] + sum(u[i] for i in I if not (J >> i & 1)) for J in range(16))

# A full block is coded by 3. Counts above 3 do not change rank:
# inserting that block into a minimizing J costs at most h(singleton)=3.
types = sorted((u for u in product(range(4), repeat=4)
                if all(rank(u[:i] + (u[i]+1,) + u[i+1:]) > rank(u)
                       for i in I if u[i] < 3)), key=rank)
r = list(map(rank, types))
assert r[0] == 0 and r[-1] == 7
below = [[(j, r[k]-r[j]) for j, u in enumerate(types[:k])
          if all(a <= b for a, b in zip(u, v))] for k, v in enumerate(types)]

def grouped(m):
    actual = [tuple(m[i] if u[i] == 3 else u[i] for i in I) for u in types]
    F = [[1]]
    for k in range(1, len(types)):
        R, v = r[k], actual[k]
        totals = [[0] * (R-d+1) for d in range(R+1)]
        for j, d in below[k]:
            n = prod(comb(b, a) for a, b in zip(actual[j], v))
            for p, f in enumerate(F[j]):
                totals[d][p] += n*f
        # Prop. 4.6: invert the incidence function (-1)^d (1+x+...+x^d).
        fv = [0] * (R+1)
        for d in range(1, R+1):
            for p, a in enumerate(totals[d]):
                signed = a if d % 2 else -a
                for q in range(p, p+d+1):
                    fv[q] += signed
        F.append(fv)
    # Prop. 4.7: H* = F* (zeta^rev)^sgn, including the diagonal term.
    H = F[-1].copy()
    for d in range(1, 8):
        for p, a in enumerate(totals[d]):
            H[p+d] += (-1)**d * a
    assert H[7] == 0 and H[:7] == H[:7][::-1]
    g = []
    for i in I:
        g.append(H[i] - sum(g[j]*comb(6-2*j, i-j) for j in range(i)))
    return tuple(g)

def disc(g):
    a, b, c, d = g  # ascending powers
    return (b*c)**2 - 4*a*c**3 - 4*b**3*d - 27*(a*d)**2 + 18*a*b*c*d

def tensor_transform(A, W):
    for i in I:
        A = np.moveaxis(np.tensordot(W, np.moveaxis(A, i, 0), axes=(1, 0)), 0, i)
    return A

T = np.empty((3, 3, 3, 3, 4), dtype=object)
for e in product(range(3), repeat=4):
    T[e] = grouped(tuple(3+i for i in e))

# C contains the ordinary monomial coefficients of 16*gamma in y_i=m_i-3.
# Each chain count has degree <=2 per block: only the first descent from
# a full block can introduce a nonconstant binomial in that block size.
W = np.array([[2, 0, 0], [-3, 4, -1], [1, -2, 1]], dtype=object)
C = tensor_transform(T, W)
P = [{sum(e[i]*9**i for i in I): int(C[e+(j,)])
      for e in product(range(3), repeat=4) if C[e+(j,)]} for j in I]

def evaluate(m):
    V = tensor_transform(C, None) if False else C
    for b in m:
        V = np.tensordot(np.array([1, b-3, (b-3)**2], dtype=object), V, axes=(0, 0))
    assert all(v % 16 == 0 for v in V)
    return tuple(int(v//16) for v in V)

print("flat types by rank:", [r.count(i) for i in range(8)])
for m in [(3,3,3,3), (3,6,9,17), (30,3,4,50)]:
    g = evaluate(m)
    assert grouped(m) == g
    print("sizes, gamma ascending, discriminant:", m, g, disc(g))

# Compute the entire shifted discriminant of 16*gamma. Base-9 exponent
# packing is lossless because each final coordinate degree is at most 8.
def mul(A, B):
    R = {}
    for i, a in A.items():
        for j, b in B.items():
            R[i+j] = R.get(i+j, 0) + a*b
    return R

a, b, c, d = P
bc, ad = mul(b,c), mul(a,d)
D = {}
for s, L, R in [(1,bc,bc), (-4,mul(a,c),mul(c,c)), (-4,mul(b,d),mul(b,b)),
                (-27,ad,ad), (18,bc,ad)]:
    for k,v in mul(L,R).items():
        D[k] = D.get(k,0) + s*v
D = {k:v for k,v in D.items() if v}
assert D[0] == 16**4 * disc(grouped((3,3,3,3)))
def exponent(k):
    return tuple(k//9**i % 9 for i in I)
m = (3,6,9,17)
assert sum(v*prod((b-3)**i for b,i in zip(m,exponent(k))) for k,v in D.items()) == 16**4*disc(evaluate(m))
print("shifted discriminant: positive, negative, zero coefficients in [0,8]^4:",
      sum(v>0 for v in D.values()), sum(v<0 for v in D.values()), 9**4-len(D))
print("scaled constant:", D[0], "least nonzero scaled coefficient:", min(D.values()))
print("least nonzero coefficient of each scaled gamma component:", [min(p.values()) for p in P])

sizes = (3,4,5,6,8,12,20,50,100,1000,10**6)
G = tensor_transform(C, np.array([[1,n-3,(n-3)**2] for n in sizes], dtype=object)) // 16
Ds = disc(tuple(G[...,j] for j in I))
ix = np.unravel_index(Ds.argmin(), Ds.shape)
m = tuple(sizes[i] for i in ix)
print("integer grid:", len(sizes)**4, "negative:", int((Ds<0).sum()),
      "zero:", int((Ds==0).sum()), "minimum:", Ds[ix], "at:", m)
if Ds[ix] < 0:
    g = grouped(m)
    assert disc(g) == Ds[ix]
    print("directly verified candidate:", m, g, disc(g))
```
