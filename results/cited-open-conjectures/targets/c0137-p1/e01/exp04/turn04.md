```python
import signal
from time import monotonic
import sympy as S
from sympy.polys.galoistools import gf_ddf_zassenhaus, gf_gcd, gf_diff

x = S.symbols("x")
def P(f):
    return S.Poly(f, x, domain=S.ZZ)
X = P(x)
def phi(k):
    return P(S.cyclotomic_poly(k, x, polys=True))

def trace(E):
    a = list(map(int, E.all_coeffs()[::-1]))
    d = (len(a)-1)//2
    assert len(a) == 2*d+1 and a == a[::-1]
    T, prev, cur = P(a[d]), P(2), X
    for j in range(1, d+1):
        if a[d+j]:
            T += a[d+j]*cur
        prev, cur = cur, X*cur-prev
    return T

def degree_certificate(T):
    a = list(map(int, T.all_coeffs()))
    d = T.degree()
    possible = (1 << (d+1))-1
    used = []
    for p in S.primerange(2, 128):
        p = int(p)
        f = [S.ZZ(c % p) for c in a]
        if gf_gcd(f, gf_diff(f,p,S.ZZ), p,S.ZZ) != [1]:
            continue
        shape = []
        for g, j in gf_ddf_zassenhaus(f,p,S.ZZ):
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
    return used, [j for j in range(1,d//2+1) if possible >> j & 1]

def real_witness(T):
    assert T.eval(2) == 1
    for h in (1,2,4,8,16,32):
        for k in range(-2*h+1, 2*h):
            if S.gcd(k,h) == 1:
                z = S.Rational(k,h)
                if T.eval(z) < 0:
                    return z
    return None

def obstruction(E,q,s):
    a = list(map(int, E.all_coeffs()))
    for p in range(s+1, 100001, s):
        if not S.isprime(p):
            continue
        for u in range(2,p):
            v = pow(u,q,p)
            if ((1+v+v*v)*(1+u+u*u)
                - pow(u,(q+1)//2,p)*(1+v)*(1+u)) % p:
                continue
            c = pow(u,(p-1)//s,p)
            if c == 1:
                continue
            val = der = 0
            for b in a:
                der, val = (der*u+val)%p, (val*u+b)%p
            if val == 0 and der:
                return p,u,der,c
    return None

class BudgetExpired(Exception):
    pass
def stop(sig, frame):
    raise BudgetExpired
signal.signal(signal.SIGALRM, stop)
signal.alarm(265)
start = monotonic()
settled, unresolved = [], []
try:
    for q in [101] + list(map(int,S.primerange(151,512))):
        N = P((1+x**q+x**(2*q))*(1+x+x**2)
              - x**((q+1)//2)*(1+x**q)*(1+x))
        E = N.exquo(phi(5))
        assert phi(5*q)+phi(10*q) == 2*E.compose(X**2)
        T = trace(E)
        used, remaining = degree_certificate(T)
        if remaining:
            unresolved.append(q)
            print("q",q,"possible proper trace factor degrees:",remaining,flush=True)
            continue
        z = real_witness(T)
        if z is None:
            unresolved.append(q)
            print("q",q,"irreducible trace; quadratic lift unsettled",flush=True)
            continue
        # Squarefree cyclotomic indices give nonzero linear coefficient;
        # at a nonsquarefree index all exponents share a divisor > 1.
        assert (E.nth(1), E.nth(3), E.nth(5)) == (0,-1,1)
        cert = [obstruction(E,q,s) for s in (2,5,q)]
        (settled if all(cert) else unresolved).append(q)
        print("q",q,"deg E",E.degree(),"trace primes",[p for p,_ in used],
              "T negative at",z,"power certificates",cert,flush=True)
        if q == 101:
            print("seed trace modular factor degrees:",used,
                  "T(z) =",T.eval(z),"T(2) =",T.eval(2),flush=True)
        if monotonic()-start > 235:
            break
except BudgetExpired:
    print("budget expired during q =",q,flush=True)
finally:
    signal.alarm(0)
print("completed tower certificates:",settled,"unresolved among completed:",unresolved)
```
