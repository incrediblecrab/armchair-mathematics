```python
from fractions import Fraction as Q
from math import comb, factorial, lcm, prod
from sympy import Matrix

def closed(k):
    m = k*k + k - 1
    d = comb(k, 2)
    L = lcm(*range(1, m))
    h1 = h2 = 0
    for h in range(1, m):
        q = L // h
        h1 += q
        h2 += q*q
    H, H2 = Q(h1, L), Q(h2, L*L)
    s = m*H - (m-1)
    T = m*m*H2 - 2*m*H + (m-1)
    E = sum((Q(2*comb(k, p+2), p*(p+1)*comb(m-1, p))
             for p in range(1, k-1)), Q(0))
    u = k*s + d
    w = k*T + d*(2*m*H2 + 1) - E
    # u and -w are the proposed first and second log derivatives at b=0.
    assert 0 <= E < Q(2*d, 3)
    assert 0 < w <= k*s*s + 4*d*s < u*u
    return u, w

def independent_traces(k):
    N = k*k
    last = N + 2*k - 2
    L = lcm(*range(1, last))
    L2 = L*L
    b1, b2 = [], []
    for n in range(N, last+1):
        a, b, c = 1, 0, 0
        for h in range(1, n):
            a, b, c = h*a, h*b+(n-h)*a, h*c+(n-h)*b
        v, rem = divmod(L*b, a)
        assert rem == 0
        b1.append(v)
        v, rem = divmod(L2*c, a)
        assert rem == 0
        b2.append(v)
    # Divide each row by (N+i-1)! and each column by j! throughout.
    A = Matrix(k, k, lambda i,j: comb(N+i+j-1, j))
    B = Matrix(k, k, lambda i,j: A[i,j]*b1[i+j])
    C = Matrix(k, k, lambda i,j: A[i,j]*b2[i+j])
    inv = A.inv(method="DM")
    X, Y = inv*B, inv*C
    tr_x2 = sum(X[i,j]*X[j,i] for i in range(k) for j in range(k))
    return Q(int(X.trace()), L), Q(int(tr_x2 - 2*Y.trace()), L2)

ranks = [*range(2, 33), 40, 48, 64, 80, 96, 128]
crosschecked = []
losses = []
for k in ranks:
    u, w = closed(k)
    if k <= 16 or k in (24, 32):
        assert independent_traces(k) == (u, w)
        crosschecked.append(k)
    losses.append(w/(u*u))
    if k in (2, 3):
        detA = prod(factorial(j)*factorial(k*k+j-1) for j in range(k))
        coefficient = detA*(u*u-w)/2
        assert coefficient.denominator == 1
        print("k, coefficient, exact curvature loss:", k, coefficient, losses[-1])
print("exact trace crosschecks:", crosschecked)
print("positive ranks:", ranks)
print("loss strictly decreases on sampled ranks:", all(x > y for x,y in zip(losses, losses[1:])))
print("floor(10^6 * loss):", [(k, 10**6*z.numerator//z.denominator)
                              for k,z in zip(ranks, losses) if k in (8, 16, 32, 64, 96, 128)])
```
