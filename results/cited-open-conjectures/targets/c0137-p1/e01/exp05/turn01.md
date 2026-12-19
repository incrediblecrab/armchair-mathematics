```python
import sympy as s
import numpy as np
from functools import cache
from sympy.polys.galoistools import gf_gcd, gf_diff, gf_ddf_zassen
from sympy.polys.domains import ZZ

x = s.symbols('x')
def phi(n):
    return s.Poly(s.cyclotomic_poly(n, x, polys=True).all_coeffs(), x, domain=ZZ)

N = 715
A = phi(N)
E = s.Poly.from_dict({(i//2,): c for (i,), c in A.terms() if i % 2 == 0}, x, domain=ZZ)
square = s.Poly(x**2, x)
assert A + phi(2*N) == 2*E.compose(square)
print("D=1: deg(E), [x^14]sum, height(E):", E.degree(), 2*E.nth(7), E.max_norm(), flush=True)

# phi(k) >= sqrt(k/2), so the sieve includes every possible index.
B = 2*E.degree()**2
tot = list(range(B+1))
for p in range(2, B+1):
    if tot[p] == p:
        for i in range(p, B+1, p):
            tot[i] -= tot[i]//p

@cache
def phi_at_2(k):
    return ((1 << k)-1) // s.prod(phi_at_2(int(j)) for j in s.divisors(k)[:-1])

R = E
removed = []
v = int(E.eval(2))
for k in range(1, B+1):
    if tot[k] > R.degree() or v % phi_at_2(k):
        continue
    f = phi(k)
    e = 0
    while R.rem(f).is_zero:
        R = R.exquo(f)
        e += 1
    if e:
        removed.append((k,e))
print("cyclotomic factors (index,multiplicity):", removed, "deg R:", R.degree(), flush=True)

def experiment():
    if R.degree() == 0:
        print("constant residual:", R.as_expr())
        return
    a = [int(c) for c in R.all_coeffs()]
    assert a == a[::-1] and len(a) % 2 == 1
    h = R.degree()//2
    # R(X) = X^h T(X+1/X).
    X = s.Poly(x, x, domain=ZZ)
    C, S = s.Poly(2, x, domain=ZZ), X
    T = s.Poly(a[h], x, domain=ZZ)
    for j in range(1,h+1):
        T += a[h-j]*S
        C, S = S, X*S-C
    t = [int(c) for c in T.all_coeffs()]

    # Every rational factor degree is a subset sum of modular factor degrees.
    mask = (1 << (h+1))-1
    for p in map(int, s.primerange(2,200)):
        f = [ZZ(c % p) for c in t]
        if len(gf_gcd(f, gf_diff(f,p,ZZ),p,ZZ)) != 1:
            continue
        ds = [k for g,k in gf_ddf_zassen(f,p,ZZ) for _ in range((len(g)-1)//k)]
        bits = 1
        for d in ds:
            bits |= bits << d
        if bits & mask != mask:
            mask &= bits
            print("T modulo", p, "factor degrees:", ds, flush=True)
        if mask.bit_count() == 2:
            break
    print("surviving T factor degrees:", [i for i in range(h+1) if mask >> i & 1], flush=True)

    def simple_roots(coeffs,p):
        u = np.arange(p,dtype=np.int64)
        y = np.zeros(p,dtype=np.int64)
        for c in coeffs:
            y = (y*u+(c%p)) % p
        for b in map(int,np.flatnonzero(y == 0)):
            z = 0
            d = len(coeffs)-1
            for i,c in enumerate(coeffs[:-1]):
                z = (z*b+(d-i)*c) % p
            if z:
                yield b,z

    def witness(coeffs,q,discriminant=False):
        for p in map(int,s.primerange(3,3000)):
            if (p-1) % q:
                continue
            for b,der in simple_roots(coeffs,p):
                u = (b*b-4) % p if discriminant else b
                test = pow(u,(p-1)//q,p)
                if u and test != 1:
                    return p,b,der,u,test

    # A simple modular root gives a Q_p embedding by Hensel's lemma.
    print("T quadratic discriminant witness (p,b,T'(b),b^2-4,power residue):",
          witness(t,2,True), flush=True)
    for D,q in [(1,2),(5,5),(11,11),(13,13)]:
        assert (2*D)%q == 0
        print("D =", D, "R(X^%d) nonpower witness (p,b,R'(b),b,power residue):" % q,
              witness(a,q), flush=True)

experiment()
```
