```python
from fractions import Fraction as F
from functools import cache
from math import factorial, lcm, prod

# Set hbar^2 = 1 but retain x. With wt(x)=1, wt(hbar^2)=3,
# [t^j]R_k has weight k+4j, so its constant in x selects just one genus.
def D(P):
    out = {}
    for a, c in P.items():
        for i, r in enumerate(a):
            b = tuple(sorted(a[:i] + (r+1,) + a[i+1:]))
            out[b] = out.get(b, 0) + c
    return out

def add_product(out, P, Q, factor=1, extra=()):
    for a, c in P.items():
        for b, d in Q.items():
            key = tuple(sorted(extra + a + b))
            out[key] = out.get(key, 0) + factor*c*d

# A(z)=sum (2k-1)!! R_k z^k. Integrating the Lenard recursion gives
# A^2 = 1 + z(2u A^2 + A A''/2 - (A')^2/4).
A = [{(): F(1)}]
Q, L = {}, {}
for k in range(1, 7):
    P = {}
    for i in range(k):
        a, b = A[i], A[k-1-i]
        add_product(P, a, b, extra=(0,))
        add_product(P, a, D(D(b)), F(1,4))
        add_product(P, D(a), D(b), F(-1,8))
    for i in range(1, k):
        add_product(P, A[i], A[k-i], F(-1,2))
    P = {a:c for a,c in P.items() if c}
    A.append(P)

    # Check against the original differential recursion, including constants.
    prev = A[k-1]
    rhs = {a:c/4 for a,c in D(D(D(prev))).items()}
    add_product(rhs, {(0,):2}, D(prev))
    add_product(rhs, {(1,):1}, prev)
    assert D(P) == {a:c for a,c in rhs.items() if c}
    assert all(2*len(a) + sum(a) == 2*k for a in P)

    R = {a:c/prod(range(1,2*k,2)) for a,c in P.items()}
    L[k] = lcm(*(c.denominator for c in R.values()))
    Q[k] = {a:int(c*L[k]) for a,c in R.items()}

# U[j] = [s^j]u(x,L[5]*s), an integer polynomial indexed by x-degree.
# It solves U = x + s Q_5[U], where Q_k = L[k] R_k.
U = [{1:1}]

@cache
def jet_product(a, j):
    if len(a) == 1:
        r = a[0]
        return {e-r:c*(factorial(e)//factorial(e-r))
                for e,c in U[j].items() if e >= r}
    out = {}
    for i in range(j+1):
        left, right = jet_product(a[:1], i), jet_product(a[1:], j-i)
        for e,c in left.items():
            for f,d in right.items():
                out[e+f] = out.get(e+f, 0) + c*d
    return out

def row(k, j):
    out = {}
    for a,c in Q[k].items():
        for e,d in jet_product(a, j).items():
            out[e] = out.get(e, 0) + c*d
    assert all((k+4*j-e) % 3 == 0 and e <= k+4*j for e in out)
    return out

for j in range(36):
    U.append(row(5, j))

def strip5(n):
    assert n != 0
    v = 0
    while n % 5 == 0:
        n //= 5
        v += 1
    return v, n

print("L5,L6 =", L[5], L[6])
for m in (1, 10, 25, 37):
    j, g = m-1, (4*m+2)//3
    c = F(row(6, j)[0], L[6]*L[5]**j)
    I = c * F(factorial(j), m)
    if m == 1:
        assert I == F(1, 24**2 * factorial(2))
        continue
    a, n = strip5(I.numerator)
    b, d = strip5(I.denominator)
    print("m,g =", m, g, "I =", I)
    print("v5(raw) =", strip5(c.numerator)[0]-strip5(c.denominator)[0],
          "v5(I) =", a-b, "unit mod 125 =", n*pow(d, -1, 125) % 125,
          "denominator exponent =", b, "conjectured D_g exponent =", g//2)
```
