```python
from math import factorial, prod
from fractions import Fraction
from itertools import groupby

def moments(x, nmax):
    m = [(1, 0, 0)]
    for n in range(1, nmax + 1):
        u, v, w = x, 0, 0
        for t in range(1, n):
            f, g = x + t, n - t
            u, v, w = f*u, f*v + g*u, f*w + g*v
        m.append((u, v, w))
    return m

def layer(x, h, r):
    s = 2*h
    m = moments(x, s + 2*r - 2)
    R = range(r)
    d = [factorial(i)*m[s+i][0] for i in R]
    L = d[-1]
    # Q contains the monic Laguerre coefficients; W = L H0^{-1}.
    Q = [[0]*r for _ in R]
    for i in R:
        Q[i][i] = 1
        for j in range(i-1, -1, -1):
            Q[i][j] = -Q[i][j+1]*(j+1)*(x+s+j)//(i-j)
    weights = [L//v for v in d]
    W = [[sum(Q[t][i]*weights[t]*Q[t][j] for t in range(max(i,j), r))
          for j in R] for i in R]
    if x == 1:
        assert all(sum(W[i][t]*m[s+t+j][0] for t in R) == L*(i == j)
                   for i in R for j in R)
    U = [[sum(W[i][t]*m[s+t+j][1] for t in R) for j in R] for i in R]
    tr1 = sum(U[i][i] for i in R)
    tr11 = sum(U[i][j]*U[j][i] for i in R for j in R)
    tr2 = sum(W[i][j]*m[s+i+j][2] for i in R for j in R)
    value, rem = divmod(prod(d)*(2*L*tr2 + tr1**2 - tr11), 2*L**2)
    assert rem == 0
    return value

def interpolate(ys):
    # Newton coefficients at 1,2,..., then conversion to ordinary powers.
    newton = []
    for j in range(len(ys)):
        q, rem = divmod(ys[0], factorial(j))
        assert rem == 0
        newton.append(q)
        ys = [v-u for u, v in zip(ys, ys[1:])]
    p = [newton.pop()]
    for j in range(len(newton)-1, -1, -1):
        p = [u-(j+1)*v for u, v in zip([newton[j]]+p, p+[0])]
    return p

def direct_layer(x, h, r):
    # Independent check: Bareiss elimination on the original matrix modulo b^3.
    m = moments(x, 2*(h+r-1))
    A = [[m[2*h+i+j] for j in range(r)] for i in range(r)]
    prev = (1, 0, 0)
    for k in range(r-1):
        a, b, c = A[k][k]
        for i in range(k+1, r):
            g, u, v = A[i][k]
            for j in range(k+1, r):
                d, e, f = A[i][j]
                l, y, z = A[k][j]
                n0 = a*d - g*l
                n1 = a*e + b*d - g*y - u*l
                n2 = a*f + b*e + c*d - g*z - u*y - v*l
                q0, r0 = divmod(n0, prev[0])
                q1, r1 = divmod(n1-prev[1]*q0, prev[0])
                q2, r2 = divmod(n2-prev[1]*q1-prev[2]*q0, prev[0])
                assert r0 == r1 == r2 == 0
                A[i][j] = (q0, q1, q2)
        prev = (a, b, c)
    return A[-1][-1][2]

def intervals(indices):
    result = []
    for _, group in groupby(enumerate(indices), lambda pair: pair[1]-pair[0]):
        run = [k for _, k in group]
        result.append((run[0], run[-1]))
    return result

for h in (0, 1):
    for r in (8, 12, 16):
        S = r*(2*h+r-1)
        p = interpolate([layer(x, h, r) for x in range(1, S+2)])
        assert not any(p[S-1:])
        x = S+2
        assert sum(c*x**k for k, c in enumerate(p)) == direct_layer(x, h, r)
        pos = [k for k in range(S-1) if p[k] > 0]
        neg = [k for k in range(S-1) if p[k] < 0]
        support = sorted(pos+neg)
        print(f"h={h} r={r} S={S}: positive k={intervals(pos)}; "
              f"counts (+,0,-)=({len(pos)},{S-1-len(support)},{len(neg)})")
        if support:
            k = support[-1]
            print("  highest k and coefficient divided by product(j!, j=0..r-1):",
                  k, Fraction(p[k], prod(factorial(j) for j in range(r))))
        if (h, r) == (0, 8) and support:
            print("  lowest k and exact coefficient:", support[0], p[support[0]])
        if neg:
            independent = interpolate([direct_layer(x, h, r) for x in range(1, S+2)])
            assert independent == p
            k = neg[0]
            print("  COUNTEREXAMPLE: I=J=", tuple(range(h, h+r)),
                  "(x,a,b) exponents=", (k, S-k-2, 2), "coefficient=", p[k])
```
