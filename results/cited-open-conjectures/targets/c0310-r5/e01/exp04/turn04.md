```python
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, gcd, prod
import sys

sys.set_int_max_str_digits(0)
K, R = 10, 36
gaps = [*range(4, 49), 64, 96, 128, 192, 256, 384, 512, 768,
        1024, 1536, 2048, 3072, 4096]
one = (1,) + (0,)*K
zero = (0,)*(K+1)

def mul(x, y):
    return tuple(sum(x[j]*y[k-j] for j in range(k+1)) for k in range(K+1))

def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))

def scale(x, c):
    return tuple(a*c for a in x)

def divide(x, y):
    q = []
    for k in range(K+1):
        a, rem = divmod(x[k] - sum(y[k-j]*q[j] for j in range(k)), y[0])
        assert rem == 0
        q.append(a)
    return tuple(q)

# (8.4) = sum_j s(n+1,j+1) (n+1)^j t^j (1-t)^(n-j),
# with unsigned Stirling numbers of the first kind.
row_indices = {m+r-2+v for r in range(3, R+1) for m in gaps for v in (0, 1)}
needed = set(range(2*R+2))
for i in row_indices:
    needed.update(range(i+2, i+R+2))

M, content = {}, {}
st = [1] + [0]*K
for n in range(max(needed)+1):
    if n:
        st = [n*st[0]] + [n*st[j]+st[j-1] for j in range(1, K+1)]
    if n in needed:
        a = [st[j]*(n+1)**j for j in range(min(n, K)+1)]
        M[n] = tuple(sum((-1)**(k-j)*comb(n-j, k-j)*a[j]
                         for j in range(min(n, k)+1)) if k <= n else 0
                     for k in range(K+1))
        content[n] = gcd(*M[n])

# Independent check of the Stirling expansion against the literal product.
for n in (2, 17, 64):
    a = list(one)
    for h in range(1, n+1):
        a = [h*a[0]] + [h*a[k]+(n+1-h)*a[k-1] for k in range(1, K+1)]
    assert tuple(a) == M[n]

Q, H = [[one]], [one]

def dot(p, row):
    out = [0]*(K+1)
    for x, y in zip(p, row):
        for j, a in enumerate(x):
            if a:
                for k in range(K+1-j):
                    out[j+k] += a*y[k]
    return tuple(out)

def top(j, i):
    return dot(Q[j], (M[i+2+k] for k in range(j+1)))

# Q_j = H_j times the degree-j monic orthogonal polynomial.
for j in range(R-1):
    h, g = H[j], top(j, j)
    H.append(g)
    alpha = mul(top(j, j+1), h)
    if j:
        alpha = sub(alpha, mul(top(j-1, j), g))
    A, B, den = mul(g, h), mul(g, g), mul(h, h)
    p = []
    for k in range(j+1):
        x = mul(A, Q[j][k-1]) if k else zero
        x = sub(x, mul(alpha, Q[j][k]))
        if k < j:
            x = sub(x, mul(B, Q[j-1][k]))
        p.append(divide(x, den))
    Q.append(p+[g])

# Remove only positive integer contents, restoring them in the determinant.
qs = [gcd(*(c for x in p for c in x)) for p in Q]
Q = [[tuple(c//s for c in x) for x in p] for p, s in zip(Q, qs)]

@lru_cache(None)
def row(i):
    s = gcd(*(content[n] for n in range(i+2, i+R+2)))
    return s, [tuple(c//s for c in M[n]) for n in range(i+2, i+R+2)]

@lru_cache(None)
def T(j, i):
    return dot(Q[j], row(i)[1])

checked = zeros = nonrising = 0
for r in range(3, R+1):
    d = r-2
    for m in gaps:
        i = m+d
        # The signed complementary cofactors are Q_d wedge Q_{d+1}
        # divided by H_{d+1}, with the two coefficient-vector contents restored.
        wedge = sub(mul(T(d, i), T(d+1, i+1)), mul(T(d, i+1), T(d+1, i)))
        z = divide(scale(wedge, qs[d]*qs[d+1]), H[d+1])
        factor = row(i)[0]*row(i+1)[0]
        I = [*range(d), i, i+1]
        J = list(range(2, r+2))
        D = sum(I)+sum(J)
        assert D == r*(r+1)+2*m
        assert z[0]*factor == (prod(M[h+2][0] for h in I) *
                               prod(b-a for a, b in combinations(I, 2)))
        assert z[1] > (D-r)*z[0]
        if (r, m) == (3, 4):
            assert z[10]*factor == 97379336517961796
        for k, c in enumerate(z):
            if c < 0:
                print("NEGATIVE (r,m,k,c):", (r, m, k, c*factor))
                print("I =", I, "J =", J, "monomial exponents =", (D-k, k))
                raise SystemExit
        checked += 1
        zeros += z.count(0)
        nonrising += sum(b <= a for a, b in zip(z, z[1:]))
    if r in (3, 12, 24, 36):
        print("Completed rank", r, "through gap", max(gaps), flush=True)
print("Minors, coefficients k=0..10, zeros, non-increasing steps:",
      checked, (K+1)*checked, zeros, nonrising)
```
