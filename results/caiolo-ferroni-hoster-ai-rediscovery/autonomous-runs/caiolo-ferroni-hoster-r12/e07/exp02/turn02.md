```python
from functools import cache
from math import comb
import sympy as sp

q = sp.Symbol("q")
def poly(v):
    return sp.Poly(v, q, domain=sp.QQ)

zero, one = poly(0), poly(1)
Q = [poly(q**i) for i in range(11)]
L = [sum(Q[:i], zero) for i in range(11)]
half = sp.Rational(1, 2)

# Keep the same quadrics, but test the observed separators as polynomial
# identities in q. Type (n,m,s): total dimension n, quotient dimension m;
# for m even s = character((-1)^(m/2) det), and for m odd merge both classes.
@cache
def hyper(T):
    n, m, s = T
    out = {}
    def add(U, c):
        if not c.is_zero:
            out[U] = out.get(U, zero) + c
    if n > m:
        add((n-1, m, s), L[n]-L[m])
    if m % 2:
        if m > 1:
            add((n-1, m-2, 0), L[m-1])
        for v in (-1, 1):
            add((n-1, m-1, v), (Q[m-1]+v*Q[m//2]).mul_ground(half))
    elif m:
        u = s*Q[m//2-1]
        add((n-1, m-2, s), L[m-1]+u)
        add((n-1, m-1, 0), Q[m-1]-u)
    assert sum(out.values(), zero) == L[n]
    return out

@cache
def gaussian(n, j):
    if j == 0 or j == n:
        return one
    return gaussian(n-1, j) + Q[n-j]*gaussian(n-1, j-1)

def flat(T):
    n, m, s = T
    return m == 0 or m >= 3 or (m == 2 and s == 1)

@cache
def sub(T):
    n = T[0]
    layer, out = {T: one}, {}
    for j in range(1, n+1):
        raw = {}
        for U, a in layer.items():
            for V, b in hyper(U).items():
                raw[V] = raw.get(V, zero) + a*b
        # The previous layer already carried the divisor [j-1]_q!.
        layer = {V: c.exquo(L[j]) for V, c in raw.items()}
        assert sum(layer.values(), zero) == gaussian(n, j)
        out.update((V, c) for V, c in layer.items() if flat(V))
    return out

@cache
def Fmu(T):
    n = T[0]
    if n == 0:
        return (one,), one
    f, mu = [zero]*(n+1), zero
    for U, c in sub(T).items():
        j = n-U[0]
        prev, u = Fmu(U)
        mu -= c*u
        weight = (-1)**(j+1)*c
        for i, p in enumerate(prev):
            term = weight*p
            for k in range(i, i+j+1):
                f[k] += term
    assert f == f[::-1] and f[0] == (-1)**n*mu
    return tuple(f), mu

def gamma(r, s):
    T = (r, r, s)
    h = [zero]*(r+1)
    counts = dict(sub(T))
    counts[T] = one
    points = counts[1, 0, 1]
    assert points*(Q[1]-one) == (Q[r//2-1]+s)*(Q[r//2]-s)
    for U, c in counts.items():
        j = r-U[0]
        for i, p in enumerate(Fmu(U)[0]):
            h[i+j] += (-1)**j*c*p
    assert h.pop().is_zero and h == h[::-1]
    g = []
    for i in range((r-1)//2+1):
        p = h[i]
        g.append(p)
        for k in range(r-2*i):
            h[i+k] -= comb(r-1-2*i, k)*p
    assert all(p.is_zero for p in h)
    return g

check3 = {
    (6,-1): 1535274, (6,1): 2066715,
    (8,-1): 2719691832780, (8,1): 3002121369261,
    (10,-1): 363229017418737872820, (10,1): 375386682877794801621,
}
for r, denoms in [(6, (3,)), (8, (1,5)), (10, (1,3,7))]:
    for s in (-1, 1):
        g = gamma(r, s)
        assert g[0].eval(3) == check3[r,s]
        d = len(g)-1
        tests = [("g0", g[0]), ("gd", g[-1])]
        for j, k in enumerate(denoms):
            # Sign-corrected k^d G(-q/k); consecutive successful signs
            # isolate d distinct negative roots without using a discriminant.
            p = sum(((-1)**i*k**(d-i)*Q[i]*a for i, a in enumerate(g)), zero)
            tests.append((f"sep/{k}", (-1)**(d-j-1)*p))
        if r == 6:
            tests.append(("disc", g[1]**2-4*g[0]*g[2]))
        print("r, epsilon:", r, s, "| gamma degrees in q:", [p.degree() for p in g])
        for label, p in tests:
            shifted = p.shift(3)
            coeffs = shifted.all_coeffs()
            pos = sum(1 for c in coeffs if c > 0)
            neg = sum(1 for c in coeffs if c < 0)
            if neg == 0 and shifted.nth(0) > 0:
                print(label, "PASS on q>=3; degree, positive coefficients:", p.degree(), pos)
            else:
                print(label, "shifted negative coefficients:", neg, "signs at 3 and +inf:",
                      sp.sign(p.eval(3)), sp.sign(p.LC()),
                      "exact real zero intervals on [3,+inf):", p.intervals(inf=3))
```
