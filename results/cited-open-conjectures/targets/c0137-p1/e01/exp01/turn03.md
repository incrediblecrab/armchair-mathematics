```python
from math import gcd
import sympy as s

x = s.symbols("x")
def P(f):
    return s.Poly(f, x, domain=s.ZZ)

def phi(n):
    return P(s.cyclotomic_poly(n, x))

def A(p):
    return P((1+x)*(1+x**p) - x**((p+1)//2))

def inflate(f, k):
    return s.Poly.from_dict({(k*i,): c for (i,), c in f.terms()}, x, domain=s.ZZ)

# At a primitive d-th root z put a=z^k, b=z^(k-1), k=(p+1)/2.
# The vanishing sum is a + 1/a + b + 1/b - 1 = 0.
# If minimal, Mann's theorem gives d | 30 since a/b = z.
# Otherwise there is a cancelling pair. Pairing with -1 gives d=3;
# pairing inverses gives orders 4 and 6, hence d=12; a cross-pair
# cancels its conjugate as well, leaving -1. Thus always d | 60.
orders = P(x**60 - 1)
ordinary, extra = [], []
for r in range(1, 120, 2):
    if gcd(r, 6) != 1:
        continue
    cycl = phi(3)
    ds = [3]
    if r % 24 in (5, 19):
        cycl *= phi(12)
        ds.append(12)
    assert A(r).gcd(orders) == cycl
    # At any root of orders, A'_(r+120j) = A'_r + j*(A'_(r+120)-A'_r).
    for d in ds:
        f = phi(d)
        b = A(r).diff().rem(f)
        c = (A(r+120).diff() - A(r).diff()).rem(f)
        assert not b.is_zero
        if not c.is_zero:
            i = c.degree()
            j = -s.Rational(b.nth(i), c.nth(i))
            assert j.q != 1 or j < 0 or not (b + int(j)*c).is_zero
    (extra if len(ds) == 2 else ordinary).append(r)
print("Exact cyclotomic factors of A, all p>3 prime: Phi_3 always simple;",
      "additional simple Phi_12 at residues mod 120:", extra,
      "; other residues checked:", len(ordinary), flush=True)

for p, n in [(29, 261), (11, 363)]:
    k = (p+1)//2
    eps = p % 24 in (5, 19)
    C = phi(12) if eps else P(1)
    R = A(p).exquo(phi(3)*C)
    L = 2*(n//(3*p))
    assert phi(n) + phi(2*n) == 2*inflate(C, L)*inflate(R, L)

    prev, cur = P(2), P(x)
    for i in range(2, k+1):
        prev, cur = cur, P(x)*cur-prev
    H = (cur+prev-P(1)).exquo(P(x+1)*(P(x*x-3) if eps else P(1)))
    h = H.degree()
    # Check R(x) = x^h H(x + 1/x) without Laurent arithmetic.
    assert sum((int(c)*P(x)**(h-i)*P(x*x+1)**i
                for (i,), c in H.terms()), P(0)) == R
    possible = set(range(h+1))
    print("\np =", p, "pair =", (n, 2*n), "H =", H.as_expr())
    for ell in s.primerange(2, 200):
        fac = H.set_modulus(ell).factor_list()[1]
        if any(e != 1 for g, e in fac):
            continue
        degs = sorted(g.degree() for g, e in fac)
        sums = {0}
        for d in degs:
            sums |= {i+d for i in sums}
        if possible - sums:
            possible &= sums
            print("  trace mod", ell, "factor degrees:", degs,
                  "remaining proper degrees:", sorted(possible-{0,h}))
        if possible == {0,h}:
            break
    assert possible == {0,h}
    # A(e^it)e^(-ikt) goes from 3 to -1 on [0,pi/p]. Its trace root
    # is in (sqrt(3),2), so was not removed; t_trace^2-4 is not a
    # square at this real embedding. Thus irreducible H gives irreducible R.
    coeff = list(map(int, R.all_coeffs()))
    for q in (2, 3, p):
        found = False
        for ell in s.primerange(3, 5000):
            if (ell-1) % q:
                continue
            for r in range(2, ell):
                if ((1+r)*(1+pow(r,p,ell))-pow(r,k,ell)) % ell:
                    continue
                v = dv = 0
                for c in coeff:
                    dv, v = (r*dv+v) % ell, (r*v+c) % ell
                t = pow(r, (ell-1)//q, ell)
                if v == 0 and dv and t != 1:
                    print("  q, ell, r, R(r), R'(r), r^((ell-1)/q) mod ell:",
                          q, ell, r, v, dv, t)
                    found = True
                    break
            if found:
                break
        assert found, (p, q)
    print("  cyclotomic product in the sum:", inflate(C,L).as_expr(),
          "; degree of noncyclotomic part:", L*R.degree(), flush=True)
```
