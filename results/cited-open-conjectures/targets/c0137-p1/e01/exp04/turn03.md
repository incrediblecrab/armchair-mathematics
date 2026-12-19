```python
import sympy as S
from sympy.polys.galoistools import gf_ddf_zassen, gf_gcd, gf_diff
from time import monotonic

x = S.symbols("x")
X = S.Poly(x, x, domain=S.ZZ)
def P(a):
    return S.Poly(a, x, domain=S.ZZ)

def phi(k):
    return P(S.cyclotomic_poly(k, x, polys=True))

def trace(E):
    a = list(map(int, E.all_coeffs()[::-1]))
    d = (len(a)-1)//2
    assert len(a) == 2*d+1 and a == a[::-1]
    T, prev, cur = P(a[d]), P(2), X
    for j in range(1, d+1):
        T += a[d+j]*cur
        prev, cur = cur, X*cur-prev
    return T  # E(y) = y^d T(y+1/y)

def degree_certificate(T):
    a = list(map(int, T.all_coeffs()))
    d = T.degree()
    possible = (1 << (d+1))-1
    used = []
    for p in S.primerange(2, 100):
        p = int(p)
        f = [S.ZZ(c % p) for c in a]
        if gf_gcd(f, gf_diff(f,p,S.ZZ), p,S.ZZ) != [1]:
            continue
        shape = []
        for g, j in gf_ddf_zassen(f,p,S.ZZ):
            shape += [j]*((len(g)-1)//j)
        assert sum(shape) == d
        bits = 1
        for j in shape:
            bits |= bits << j
        if possible & bits != possible:
            used.append((p,shape))
            possible &= bits
        if possible == 1+(1 << d):
            return used, []
    return used, [j for j in range(1, d//2+1) if possible >> j & 1]

def real_witness(T):
    assert T.eval(2) == 1
    for h in (1,2,4,8,16,32):
        for k in range(-2*h+1, 2*h):
            if S.gcd(k,h) != 1:
                continue
            z = S.Rational(k,h)
            if T.eval(z) < 0:
                return z  # a real root in (z,2), hence zeta^2-4 < 0 there
    return None

def obstruction(E,q,s):
    a = list(map(int, E.all_coeffs()))
    for p in range(s+1, 60001, s):
        if not S.isprime(p):
            continue
        for u in range(2,p):
            v = pow(u,q,p)
            if ((1+v+v*v)*(1+u+u*u)
                - pow(u,(q+1)//2,p)*(1+v)*(1+u)) % p:
                continue
            char = pow(u,(p-1)//s,p)
            if char == 1:
                continue
            val = der = 0
            for c in a:
                der, val = (der*u+val)%p, (val*u+c)%p
            if val == 0 and der:
                return (p,u,der,char)
    return None

start = monotonic()
for q in [101] + list(S.primerange(151,252)):
    q = int(q)
    N = P((1+x**q+x**(2*q))*(1+x+x**2)
          - x**((q+1)//2)*(1+x**q)*(1+x))
    E = N.exquo(phi(5))
    assert phi(5*q)+phi(10*q) == 2*E.compose(X**2)
    T = trace(E)
    used, remaining = degree_certificate(T)
    if remaining:
        print("q",q,"trace degrees not excluded",remaining,flush=True)
    else:
        z = real_witness(T)
        if z is None:
            print("q",q,"irreducible trace; quadratic lift unsettled",flush=True)
        else:
            # E is irreducible by the real embedding. It cannot be cyclotomic:
            # its linear coefficient vanishes, but its support contains 3 and 5.
            assert (E.nth(1), E.nth(3), E.nth(5)) == (0,-1,1)
            cert = [obstruction(E,q,s) for s in (2,5,q)]
            print("q",q,"degree E",E.degree(),"trace primes",[p for p,_ in used],
                  "negative trace at",z,"power certificates",cert,flush=True)
            if q == 101:
                print("seed trace modular factor degrees:",used,
                      "; T(z) =",T.eval(z),flush=True)
    if monotonic()-start > 225:
        print("budget reached after q =",q,flush=True)
        break
```
