```python
import sympy as s

x = s.symbols("x")
A = [
    -72*(x**2-7)**2*(2*x**2+1),
    -36*x*(8*x**6-111*x**4-221),
    -36*(x**2-1)*(110*x**6-1191*x**4+45*x**2-98),
    -162*x*(x**2-1)**2*(16*x**4-137*x**2+13),
    -81*(x**2-1)**3*(4*x**2-1)*(x**2-7),
]
def L(f):
    return s.expand(sum(a*s.diff(f,x,j) for j,a in enumerate(A)))

shift = max(s.degree(a,x)-j for j,a in enumerate(A))
f = 1/x + s.Rational(38,91)/x**3
v = L(f)
c5, c3 = v.coeff(x,5), v.coeff(x,3)
num, den = s.fraction(c3)
print("shift, coefficients at x^5 and x^3:", shift, c5, c3)
print("numerator and denominator factors:", s.factorint(num), s.factorint(den))
print("exceptional family primes:", [p for p in s.factorint(num*den) if p%6 == 5])

# Check the rational-function argument after exact cancellation, including
# p=23, where the x^3 test is silent, and p=5, where there is only one hole.
for p in (5,11,17,23,29,41,47):
    n, m = (p-1)//2, (p-2)//3
    P = lambda t: s.Poly(t, x, modulus=p)
    X, one = P(x), P(1)
    rows = [one, X]
    for r in range(1,m+1):
        rows.append(((2*r+1)*X*rows[-1]-r*rows[-2])*pow(r+1,-1,p))
    G = (rows[m-1]*rows[m]*rows[m+1]).monic()
    assert G.degree() == p-2
    assert (int(G.nth(p-4))-38*pow(91,-1,p)) % p == 0
    Ap = [P(a) for a in A]
    deriv = G
    LG = P(0)
    for a in Ap:
        LG += a*deriv
        deriv = deriv.diff()
    assert LG.is_zero

    M = X**(p-1)+one
    g = G.gcd(M)
    N, B = G.exquo(g), M.exquo(g)
    holes = [c for c in range(1,p) if pow(c,n,p)==p-1 and
             all(q.eval(c) != 0 for q in [])]  # enumerate nonresidues first
    Q = [P(sum(int(t)*x**(i//2) for (i,),t in rows[r].terms()))
         for r in (m-1,m,m+1)]
    holes = [c for c in holes if all(q.eval(c) != 0 for q in Q)]
    U = len(holes)
    assert B.degree() == 2*U

    W = P(0)
    for j,a in enumerate(Ap):
        W += a*N*B**(4-j)
        N = N.diff()*B-(j+1)*N*B.diff()
    E = B**5
    assert not W.is_zero
    g = W.gcd(E)
    W, E = W.exquo(g), E.exquo(g)
    ord0 = min(mon[0] for mon,t in W.terms())
    deg_inf = W.degree()-E.degree()
    assert E.eval(0) != 0 and ord0 >= p
    assert deg_inf <= 3 and E.degree() <= 10*U
    assert p <= 3+10*U
    if c3.p % p:
        assert deg_inf == 3 and (int(W.LC())*pow(int(E.LC()),-1,p)*den-num)%p == 0
    print("(p,U,ord_0(LR),deg numerator - deg denominator,total finite pole order):",
          (p,U,ord0,deg_inf,E.degree()))
    if p == 23:
        print("p=23 missed nonresidues:", holes)
```
