```python
import sympy as S
from time import monotonic

x = S.symbols("x")
def P(f):
    return S.Poly(f, x, domain=S.ZZ)
def phi(k):
    return S.Poly(S.cyclotomic_poly(k, x, polys=True), x, domain=S.ZZ)

qs = [103] + [int(q) for q in S.primerange(3, 151) if q not in (5, 101, 103)]
D = 2*(max(qs)-1)
orders = {}
for k, d in enumerate(S.sieve.totientrange(1, 2*D*D+1), 1):
    if d <= D:
        orders.setdefault(int(d), []).append(k)

def index(f):
    v = abs(int(f.eval(2)))
    for k in orders.get(f.degree(), []):
        if (not v or (pow(2, k, v)-1) % v == 0) and phi(k) == f:
            return k
    return None

def obstruction(R, q, s):
    coeff = list(map(int, R.all_coeffs()))
    for p in range(s+1, 20001, s):
        if not S.isprime(p):
            continue
        h = (p-1)//s
        for u in range(2, p):
            v = pow(u, q, p)
            if ((1+v+v*v)*(1+u+u*u)
                - pow(u, (q+1)//2, p)*(1+v)*(1+u)) % p:
                continue
            c = pow(u, h, p)
            if c == 1:
                continue
            a = b = 0
            for z in coeff:
                b, a = (b*u+a) % p, (a*u+z) % p
            if a == 0 and b:
                return (p, u, b, c)
    return None

start = monotonic()
print("q | removed (index,multiplicity) | deg R | (p,u,R'(u),character) for s=2,5,q",
      flush=True)
for q in qs:
    N = P((1+x**q+x**(2*q))*(1+x+x**2)
          - x**((q+1)//2)*(1+x**q)*(1+x))
    E = N.exquo(phi(5))
    seed = phi(5*q) + phi(10*q)
    assert seed == 2*E.compose(P(x**2))
    unit, fs = E.factor_list()
    assert unit == 1 and S.prod(f**e for f,e in fs) == E
    C = P(1)
    removed, other = [], []
    for f, e in fs:
        k = index(f)
        if k is None:
            other.extend([f]*e)
        else:
            removed.append((k,e))
            C *= f**e
    R = E.exquo(C)
    H = R.compose(P(x**2))
    assert seed.exquo(C.compose(P(x**2))) == 2*H
    if len(other) > 1:
        f = other[0].compose(P(x**2))
        g = H.exquo(f)
        assert f.degree() > 0 and g.degree() > 0 and H == f*g
        print("COUNTEREXAMPLE", (5*q,10*q), "removed at y=x^2:", removed,
              "residual=2*f*g; f ascending coefficients:", f.all_coeffs()[::-1],
              "g=R(x^2)/f of degree", g.degree(), flush=True)
        break
    cert = [obstruction(R,q,s) for s in (2,5,q)] if other else []
    print(q, removed, R.degree(), cert, flush=True)
    if monotonic()-start > 235:
        print("time budget reached after completed q =", q, flush=True)
        break
```
