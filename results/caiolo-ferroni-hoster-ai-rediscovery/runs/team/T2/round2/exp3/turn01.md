```python
from functools import cache
from math import comb
import sympy as sp

Q = sp.Symbol("Q")
Y = sp.Poly(Q, Q, domain=sp.ZZ)
one = Y**0
zero = one - one

@cache
def gaussian(n, k, field):
    if not 0 <= k <= n:
        return zero if field == 0 else 0
    if k == 0 or k == n:
        return one if field == 0 else 1
    t = Y if field == 0 else field
    return gaussian(n-1, k-1, field) + t**k * gaussian(n-1, k, field)

@cache
def spaces(n, parent, child, field):
    t = Y if field == 0 else field
    if not parent:
        assert not child
        return [(u, gaussian(n, u, field)) for u in range(n+1)]
    if child:
        return [(u, gaussian(n-1, u-1, field)) for u in range(1, n+1)]
    return [(u, t**u * gaussian(n-1, u, field)) for u in range(n)]

def rank(T):
    i, j, e = T
    return i+j-e

@cache
def lower(T, q):
    i, j, e = T
    return [((u,v,f), m*n)
            for f in range(e+1)
            for u,m in spaces(i,e,f,q)
            for v,n in spaces(j,e,f,0)
            if (u,v,f) != T]

@cache
def mu(T, q):
    if rank(T) == 0:
        return one
    return -sum((w*mu(S,q) for S,w in lower(T,q)), zero)

def check_characteristic(T, q):
    a,b,_ = T
    r = rank(T)
    chi = [zero]*(r+1)
    for S,w in lower(T,q) + [(T,one)]:
        chi[r-rank(S)] += w*mu(S,q)
    factored = [one]
    for root in [q**i for i in range(a)] + [Y**j for j in range(1,b)]:
        temp = [zero] + factored
        for k,c in enumerate(factored):
            temp[k] -= root*c
        factored = temp
    assert chi == factored

@cache
def augmented(T, q):
    r = rank(T)
    if r == 0:
        return (one,)
    out = [zero]*(r+1)
    for S,w in lower(T,q):
        d = r-rank(S)
        for k,c in enumerate(augmented(S,q)):
            term = (-1)**(d+1)*w*c
            for j in range(k,k+d+1):
                out[j] += term
    assert out == out[::-1]
    return tuple(out)

def chow_gamma(T, q):
    r = rank(T)
    h = list(augmented(T,q))
    for S,w in lower(T,q):
        d = r-rank(S)
        for k,c in enumerate(augmented(S,q)):
            h[k+d] += (-1)**d*w*c
    assert h.pop() == zero and h == h[::-1]
    residual = h[:]
    g = []
    for k in range((r-1)//2+1):
        g.append(residual[k])
        for j in range(r-2*k):
            residual[k+j] -= comb(r-1-2*k,j)*g[k]
    assert all(c == zero for c in residual)
    return h,g

def certify(p):
    if p.is_zero:
        return "identically zero"
    if p.eval(2) > 0 and min(p.shift(2).all_coeffs()) >= 0:
        return "+"
    return ("value at 2", p.eval(2), "isolated roots",
            p.intervals(inf=2, eps=sp.Rational(1,10**6)))

def support(p):
    return min(k for (k,),c in p.terms()), p.degree()

for a in range(3,7):
    for b in range(3,7):
        if a+b not in (8,9):
            continue
        for q in (2,3):
            T = (a,b,1)
            check_characteristic(T,q)
            h,g = chow_gamma(T,q)
            A,B,C,D = g
            assert A == q**comb(a,2)*Y**comb(b,2)
            delta = B**2*C**2 - 4*A*C**3 - 4*B**3*D - 27*A**2*D**2 + 18*A*B*C*D
            decreasing = [certify(p*A.diff()-p.diff()*A) for p in (B,C,D)]
            print((a,b,q), "signs(g0,g1,g2,g3,disc) on [2,inf):",
                  [certify(p) for p in [*g,delta]],
                  "disc support endpoints:", support(delta),
                  "all nonzero disc coefficients positive:", all(c>0 for m,c in delta.terms()),
                  "normalized gamma1..3 decreasing:", decreasing, flush=True)
            if (a,b,q) == (5,3,2):
                print("symbolic g (ascending z):", [p.as_expr() for p in g])
                print("Q=3: H*, g, discriminant:",
                      [p.eval(3) for p in h], [p.eval(3) for p in g], delta.eval(3))
```
