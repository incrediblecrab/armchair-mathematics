```python
from functools import lru_cache
from importlib.util import find_spec
from math import gcd
import signal
import sympy as S
from sympy.polys.galoistools import gf_ddf_zassenhaus, gf_diff, gf_gcd

if find_spec("flint") is not None:
    from flint import nmod_poly
else:
    nmod_poly = None

x = S.symbols("x")
X = S.Poly(x, x, domain=S.ZZ)

def phi(k):
    return S.cyclotomic_poly(k, x, polys=True)

def base(q):
    A = list(map(int, phi(5*q).all_coeffs()[::-1]))
    B = list(map(int, phi(10*q).all_coeffs()[::-1]))
    assert len(A) == len(B) == 4*(q-1)+1
    assert all(a == (-1)**i*b for i,(a,b) in enumerate(zip(A,B)))
    E = S.Poly.from_list(A[::2][::-1], x, domain=S.ZZ)
    N = (1+X**q+X**(2*q))*(1+X+X**2)-X**((q+1)//2)*(1+X**q)*(1+X)
    assert E*(1+X+X**2+X**3+X**4) == N
    assert (E.nth(1),E.nth(3),E.nth(5)) == (0,-1,1)
    return E

def trace(q):
    # D_j(y+1/y) = y^j + y^(-j).
    @lru_cache(None)
    def D(j):
        if j == 0:
            return 0*X+2
        if j == 1:
            return X
        h = j//2
        if j % 2:
            return D(h)*D(h+1)-X
        return D(h)**2-2
    T = ((1+D(q))*(1+X)-D((q+1)//2)-D((q-1)//2)).exquo(X**2+X-1)
    assert T.degree() == q-1 and T.LC() == 1 and T.eval(2) == 1
    return T

def rem2(a,b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def gcd2(a,b):
    while b:
        a,b = b,rem2(a,b)
    return a

def seed_rabin():
    T = trace(101)
    F = sum((int(c)&1)<<i for i,c in enumerate(T.all_coeffs()[::-1]))
    assert F.bit_length() == 101 and T.eval(0) == -3
    r = 2
    checkpoints = []
    for j in range(1,101):
        r = rem2(sum(1<<(2*i) for i in range(r.bit_length()) if (r>>i)&1), F)
        if j in (20,50):
            g = gcd2(F,r^2)
            assert g == 1
            checkpoints.append((j,hex(r),g))
    assert r == 2
    print("q=101: trace mod 2 (bit i = coefficient of x^i):",hex(F),
          "Rabin (j, x^(2^j) mod F, gcd with x^(2^j)-x):",checkpoints,
          "final residue at j=100:",r,flush=True)

def degree_certificate(T):
    a = list(map(int,T.all_coeffs()))
    d = T.degree()
    possible = (1<<(d+1))-1
    used = []
    for p in map(int,S.primerange(2,100)):
        if nmod_poly is not None:
            f = nmod_poly([c%p for c in reversed(a)],p)
            if f.gcd(f.derivative()).degree() > 0:
                continue
            shape = sorted(g.degree() for g,e in f.factor()[1] for _ in range(e))
        else:
            f = [S.ZZ(c%p) for c in a]
            if gf_gcd(f,gf_diff(f,p,S.ZZ),p,S.ZZ) != [1]:
                continue
            shape = [j for g,j in gf_ddf_zassenhaus(f,p,S.ZZ)
                     for _ in range((len(g)-1)//j)]
        assert sum(shape) == d
        bits = 1
        for j in shape:
            bits |= bits<<j
        if (possible & bits) != possible:
            used.append(p)
            possible &= bits
        if possible == 1+(1<<d):
            return used
    return None

def negative_point(T):
    for h in (1,2,4,8,16,32):
        for k in range(1-2*h,2*h):
            if gcd(k,h) == 1:
                z = S.Rational(k,h)
                if T.eval(z) < 0:
                    return z
    return None

def obstruction(E,q,s):
    a = list(map(int,E.all_coeffs()))
    for h in range(1, min(2000,300000//s)+1):
        p = 1+s*h
        if not S.isprime(p):
            continue
        for u in range(2,p):
            v = pow(u,q,p)
            if ((1+v+v*v)*(1+u+u*u)
                - pow(u,(q+1)//2,p)*(1+v)*(1+u))%p:
                continue
            c = pow(u,h,p)
            if c == 1:
                continue
            r = dr = 0
            for b in a:
                dr,r = (u*dr+r)%p,(u*r+b)%p
            if r == 0 and dr:
                return p,u,dr,c
    return None

class Budget(Exception):
    pass
def stop(sig,frame):
    raise Budget

seed_rabin()
signal.signal(signal.SIGALRM,stop)
signal.alarm(265)
settled,unresolved = [],[]
try:
    for q in map(int,S.primerange(433,1010)):
        E,T = base(q),trace(q)
        primes,z = degree_certificate(T),negative_point(T)
        if not primes or z is None:
            print("q",q,"trace certificate incomplete; factoring E exactly",flush=True)
            unit,fs = E.factor_list()
            assert unit == 1 and S.prod(f**e for f,e in fs) == E
            nc = [f for f,e in fs if not f.is_cyclotomic for _ in range(e)]
            if len(nc) > 1:
                R = S.prod(nc)
                F = nc[0].compose(X**2)
                H = R.compose(X**2)
                G = H.exquo(F)
                assert F*G == H and min(F.degree(),G.degree()) > 0
                print("COUNTEREXAMPLE",5*q,10*q,"residual 2FG;",
                      "removed base factors",[(f.as_expr(),e) for f,e in fs if f.is_cyclotomic],
                      "F ascending coefficients",F.all_coeffs()[::-1],
                      "G=R(x^2)/F, degree",G.degree(),flush=True)
                break
            if not nc:
                print(q,"constant residual 2",flush=True)
                settled.append(q)
                continue
            R = nc[0]
        else:
            R = E
        cert = [obstruction(R,q,s) for s in (2,5,q)]
        (settled if all(cert) else unresolved).append(q)
        print("q",q,"deg R",R.degree(),"trace primes",primes,"negative at",z,
              "(p,u,derivative,character) for 2,5,q",cert,flush=True)
except Budget:
    print("budget expired during q =",q,flush=True)
finally:
    signal.alarm(0)
print("new complete towers:",settled,"inconclusive completed tests:",unresolved)
```
