```python
import sympy as S
from time import monotonic

x = S.symbols("x")
q = 101

def P(expr):
    return S.Poly(expr, x, domain=S.ZZ)

def phi(k):
    return P(S.cyclotomic_poly(k, x))

N = P((1+x**q+x**(2*q))*(1+x+x**2)
      - x**((q+1)//2)*(1+x**q)*(1+x))
E = N.exquo(phi(5))
seed = phi(5*q) + phi(10*q)
assert seed == 2*E.compose(P(x**2))
print("seed identity verified; degree E =", E.degree(), flush=True)

start = monotonic()
unit, factors = E.factor_list()
assert unit == 1 and S.prod(f**e for f,e in factors) == E
print("exact ZZ factorization (degree,multiplicity):",
      [(f.degree(),e) for f,e in factors], "seconds", round(monotonic()-start,2),
      flush=True)

# phi(k) >= sqrt(k/2), so this checks every possible cyclotomic index.
D = E.degree()
orders = {}
for k, d in enumerate(S.sieve.totientrange(1, 2*D*D+1), 1):
    if d <= D:
        orders.setdefault(int(d), []).append(k)

def cyclo_index(f):
    v = abs(int(f.eval(2)))
    for k in orders[f.degree()]:
        if v and (pow(2,k,v)-1) % v == 0 and phi(k) == f:
            return k
    return None

C = P(1)
noncyc = []
removed = []
for f,e in factors:
    k = cyclo_index(f)
    if k is None:
        noncyc.append((f,e))
    else:
        C *= f**e
        removed.append((k,e))
R = E.exquo(C)
assert seed.exquo(C.compose(P(x**2))) == 2*R.compose(P(x**2))
print("removed (index,multiplicity):", removed, "; degree R:", R.degree(),
      flush=True)

def obstruction(R, s):
    # A simple root u mod p lifts to Q_p, giving an embedding alpha -> lift(u).
    # If u is not an s-th power in F_p, neither is alpha in Q(alpha).
    coeff = list(map(int,R.all_coeffs()))
    for h in range(1, 2001):
        p = s*h+1
        if not S.isprime(p):
            continue
        for u in range(2,p):
            char = pow(u,h,p)
            if char == 1:
                continue
            v = pow(u,q,p)
            if ((1+v+v*v)*(1+u+u*u)
                - pow(u,(q+1)//2,p)*(1+v)*(1+u)) % p:
                continue
            val = der = 0
            for c in coeff:
                der, val = (der*u+val)%p, (val*u+c)%p
            if val == 0 and der != 0:
                return p,u,val,der,char
    return None

if sum(e for f,e in noncyc) > 1:
    f = noncyc[0][0].compose(P(x**2))
    H = R.compose(P(x**2))
    g = H.exquo(f)
    assert f.degree() > 0 and g.degree() > 0 and f*g == H
    print("COUNTEREXAMPLE:", (5*q,10*q), "residual=2*f*g",
          "f ascending coefficients", list(reversed(f.all_coeffs())),
          "g degree", g.degree(), "g=R(x^2)/f")
elif noncyc:
    for s in (2,5,q):
        print("power",s,"certificate (p,u,R(u),R'(u),u^((p-1)/s)) mod p:",
              obstruction(R,s), flush=True)
else:
    print("residual is 2 throughout this tower")
```
