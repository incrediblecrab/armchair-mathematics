```python
from functools import cache
from math import comb, lcm
import sympy as s

types = sorted(
    [(i+j-e, i, j, e) for e in (0, 1)
     for i in range(e, 5+e) for j in range(e, 5+e) if i+j-e <= 6],
    reverse=True
)

@cache
def gamma(q, n):
    @cache
    def gaussian(a, b):
        if not 0 <= b <= a:
            return 0
        if b == 0 or b == a:
            return 1
        return gaussian(a-1, b-1) + q**b * gaussian(a-1, b)

    @cache
    def count(side, i, k, e, f):
        def C(h):
            if h > k:
                return 0
            if k == 5:
                return 1
            return gaussian(5-h, k-h) if side == 0 else comb(n-h, k-h)
        if e:
            return C(i) if f else 0
        return C(i+1) if f else C(i)-C(i+1)

    H = {}
    for typ in types:
        r, i, j, e = typ
        D = 7-r
        # F*^{-1} H* = (zeta^rev)^sgn (Props. 4.6-4.7).
        # Combine the unique top term with the right-hand side (-x)^D.
        h = [(-1)**(D+1)] * D
        for (t, k, l, f), hv in H.items():
            d = t-r
            if d <= 0:
                continue
            m = count(0, i, k, e, f) * count(1, j, l, e, f)
            if m:
                for a, v in enumerate(hv):
                    v *= (-1)**(d+1) * m
                    for b in range(d+1):
                        h[a+b] += v
        assert h == h[::-1]
        H[typ] = h
    h = H[(0, 0, 0, 0)]
    g = []
    for k in range(4):
        g.append(h[k] - sum(g[j]*comb(6-2*j, k-j) for j in range(k)))
    return tuple(g)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

u,v = s.symbols('u v')  # q-2 and n-6
def poly(a):
    return s.Poly(a, u, v, domain=s.QQ)

def basis(z, degree):
    out = [poly(1)]
    for k in range(1, degree+1):
        out.append((out[-1]*poly(z-k+1)).mul_ground(s.Rational(1,k)))
    return out

U, V = basis(u,10), basis(v,4)
G = []
for k in range(4):
    rows = [differences([gamma(q,n)[k] for n in range(6,11)])
            for q in range(2,13)]
    p = poly(0)
    for j in range(5):
        for i, c in enumerate(differences([row[j] for row in rows])):
            p += (U[i]*V[j]).mul_ground(c)
    G.append(p)

for q,n in [(2,11), (13,6), (17,31), (128,1000)]:
    assert tuple(p.eval({u:q-2,v:n-6}) for p in G) == gamma(q,n)

g = gamma(2,6)
print("q=2 n=6 gamma ascending:", g, "discriminant:", disc(g))
scale = lcm(*(int(p.clear_denoms()[0]) for p in G))
I = [p.mul_ground(scale).set_domain(s.ZZ) for p in G]
D = disc(I)  # scale^4 times the discriminant
assert D.eval({u:0,v:0}) == scale**4 * disc(g)
print("common gamma scale:", scale)
for label, p in zip(["g0","g1","g2","g3","disc"], I+[D]):
    coeff = p.coeffs()
    print(label, "bidegree", p.degree_list(), "nonzero coefficients", len(coeff),
          "negative", sum(1 for c in coeff if c<0),
          "minimum nonzero", min(coeff), "constant", p.coeff_monomial(1))

if all(c >= 0 for c in D.coeffs()) and D.coeff_monomial(1)>0:
    print("GLOBAL CERTIFICATE: the shifted discriminant is positive throughout q>=2,n>=6.")
else:
    # Each isolating interval has width <1. Test its neighboring integers
    # on both sides: this detects every negative interval containing an integer.
    qs = sorted(set(list(s.primerange(2,128)) + [2**k for k in range(2,17)]
                    + [3**k for k in range(2,9)]))
    hit = False
    for q in qs:
        p = D.eval(u,q-2)
        probes = {0}
        if not all(c >= 0 for c in p.all_coeffs()):
            for (lo,hi), mult in p.intervals(inf=0,eps=s.Rational(1,4)):
                for z in [s.floor(lo),s.ceiling(hi)]:
                    probes.update(int(z)+i for i in (-1,0,1))
        for w in sorted(i for i in probes if i>=0):
            if p.eval(w)<0:
                n = w+6
                g = gamma(q,n)
                assert p.eval(w) == scale**4 * disc(g)
                print("COUNTEREXAMPLE q,n,gamma,discriminant:", q,n,g,disc(g))
                hit = True
                break
        if hit:
            break
    if not hit:
        print("No negative discriminant at any integer n>=6 for these q:", qs)
        print("Scaled gamma polynomials: for each v-degree, ascending coefficients in u")
        for p in I:
            print([[int(p.coeff_monomial(u**i*v**j)) for i in range(11)] for j in range(5)])
```
