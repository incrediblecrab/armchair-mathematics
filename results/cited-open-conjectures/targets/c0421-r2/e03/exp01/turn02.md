```python
from itertools import permutations
from math import comb, prod
import sympy as s

# Check the pole-counting step directly, starting with Rodrigues' coefficients.
for p, m in [(7, 2), (11, 4), (13, 4), (13, 5), (31, 10), (31, 14),
             (113, 38), (131, 64)]:
    X = s.symbols("x")
    x = s.Poly(X, X, modulus=p)
    one = x**0
    zero = 0*x
    n = (p-1)//2
    nr = [c for c in range(1, p) if pow(c, n, p) == p-1]

    def coefficients(r):
        return [(-1)**k * comb(r,k) * comb(2*r-2*k,r) * pow(2,-r,p) % p
                for k in range(r//2+1)]

    def P(r):
        return sum((a*x**(r-2*k) for k,a in enumerate(coefficients(r))), zero)

    def Q(r, c):
        v = 0
        for a in coefficients(r):
            v = (v*c+a) % p
        return v

    roots = [[c for c in nr if Q(r,c) == 0] for r in (m-1,m,m+1)]
    missed = sorted(set(nr).difference(*roots))
    U = len(missed)
    G = (m+1)*P(m-1)*P(m)*P(m+1)
    F = one+x**(p-1)
    common = G.gcd(F)
    N, H = G.exquo(common), F.exquo(common)
    assert H == prod((x*x-c for c in missed), start=one)
    assert H.degree() == 2*U and H.gcd(H.diff()) == one

    def delta(f):
        return (one-x*x)*f.diff()

    rows = [[zero,(2*m+1)*x,-m*one,zero]]
    for i in range(4):
        b = rows[-1]
        rows.append([delta(b[j])+m*((2*j-3)*x*b[j]
                    + ((4-j)*b[j-1] if j else zero)
                    - ((j+1)*b[j+1] if j<3 else zero)) for j in range(4)])
    cof = []
    for i in range(5):
        minor = rows[:i]+rows[i+1:]
        t = zero
        for perm in permutations(range(4)):
            inv = sum(perm[a]>perm[b] for a in range(4) for b in range(a+1,4))
            t += (-1)**(inv+i)*prod((minor[j][k] for j,k in enumerate(perm)), start=one)
        cof.append(t)

    def cleared(A, B):
        # Returns B^5 L(A/B); the i-th derivative has denominator dividing B^(i+1).
        W = zero
        for i in range(5):
            W += cof[i]*A*B**(4-i)
            if i < 4:
                A = (one-x*x)*(A.diff()*B-(i+1)*A*B.diff())
        return W

    assert cleared(G,one).is_zero
    W = cleared(N,H)
    V = cleared(N.exquo(x),H)
    assert not W.is_zero and (W+x**p*V).is_zero
    ord0 = min(a for (a,),v in W.terms())
    d = 3*m-(p-1)
    assert ord0 >= p and W.degree() == d+8+10*U
    print(f"p={p} m={m} d={d} U={U} bound={(2*p-3*m)//10} "
          f"poles={H.degree()} ord0(W)={ord0} deg(W)={W.degree()}")

    if (p,m) == (13,5):
        print("roots in rows 4,5,6:", roots, "missed:", missed)
        c = 6
        vals = [Q(r,c) for r in range(n+1)]
        print("full-row check: c, Euler power, Q_0..Q_n, product =",
              c, pow(c,n,p), vals, prod(vals)%p)
```
