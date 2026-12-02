```python
from fractions import Fraction
import sympy as sp

n = 7
full = (1 << n) - 1
a_sides = 0b0010101  # sides 1,3,5
edges = [(1 << i) | (1 << ((i + 1) % n)) for i in range(n)]
inside = [sum(1 << i for i, e in enumerate(edges) if e & ~s == 0)
          for s in range(full + 1)]
types = sorted((s.bit_count() + m.bit_count(), s, m)
               for s in range(full + 1) for m in range(full)
               if m & ~inside[full ^ s] == 0)
N = len(types)
print("flat types by rank:", [sum(r == j for r, s, m in types) for j in range(8)])
up = [[] for _ in types]
for i, (r, s, m) in enumerate(types):
    for j in range(i + 1, N):
        q, t, k = types[j]
        if q > r and not (s & ~t or m & ~(inside[t] | k)):
            up[i].append((j, q - r, k & ~m))

# Write Z(c)_{FG}=c^d. The twisted reverse kernel is Z(-x)^(-1) Z(-1).
# Hence A H* = Z(-x), with A_{FG}=(-1)^d (1+x+...+x^d), including d=0.
def gamma(a, b):
    weights = [a**((m & a_sides).bit_count()) * b**((m & ~a_sides).bit_count())
               for m in range(full + 1)]
    def H(x):
        factor = [(-1)**d * sum(x**k for k in range(d + 1)) for d in range(8)]
        h = [0] * N
        for i in reversed(range(N)):
            h[i] = (-x)**(n - types[i][0]) - sum(
                factor[d] * weights[m] * h[j] for j, d, m in up[i])
        return h[0]
    c0, c3 = H(0), -H(-1)
    U = H(1) - 64*c0 - c3
    V = H(-2) - c0 + 8*c3
    c1, rem = divmod(U - V, 18)
    assert rem == 0
    c2, rem = divmod(U - 16*c1, 4)
    assert rem == 0
    g = (c0, c1, c2, c3)
    for x in (2, 3, -3):
        assert H(x) == sum(c * x**i * (1+x)**(6-2*i) for i, c in enumerate(g))
    return g

grid = {(a,b): gamma(a,b) for a in range(1,5) for b in range(1,6)}
for a in range(1,5):
    print("a =", a, "gamma tuples for b=1,...,5:", [grid[a,b] for b in range(1,6)])

# Recover monomial coefficients in u=a-1, v=b-1.
u, v, z = sp.symbols("u v z")
def vinv(k):
    return sp.Matrix([[i**j for j in range(k)] for i in range(k)]).inv()
L, R = vinv(4), vinv(5).T
C = []
for k in range(4):
    M = L * sp.Matrix(4,5,lambda i,j: grid[i+1,j+1][k]) * R
    C.append(sp.Poly.from_dict({(i,j): M[i,j] for i in range(4) for j in range(5)},
                               (u,v), domain=sp.ZZ))
assert tuple(int(p.eval({u:4,v:6})) for p in C) == gamma(5,7)

d,c,b,a = C
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
co = D.coeffs()
print("shifted discriminant: bidegree, terms, negative terms, min/max nonzero, constant:",
      D.degree_list(), len(co), sum(int(k < 0) for k in map(int,co)),
      min(co), max(co), D.nth(0,0))
for aa,bb in [(1,1),(4,5)]:
    g = sp.Poly(sum(k*z**i for i,k in enumerate(grid[aa,bb])),z)
    print((aa,bb), "disc:", g.discriminant(), "isolators:", g.intervals(eps=sp.Rational(1,1000)))

# Seek two common rational separators, certified coefficientwise on the full quadrant.
terms = [tuple(int(h.nth(i,j)) for h in C) for i in range(4) for j in range(5)]
qs = sorted({Fraction(p,q) for p in range(1,81) for q in range(1,41)},
            key=lambda f:(f.numerator+f.denominator,f.denominator))
def vals(f):
    p,q = f.numerator,f.denominator
    return [h0*q**3-h1*p*q*q+h2*p*p*q-h3*p**3 for h0,h1,h2,h3 in terms]
neg = [f for f in qs if max(vals(f)) <= 0 and vals(f)[0] < 0]
pos = [f for f in qs if min(vals(f)) >= 0 and vals(f)[0] > 0]
pair = next(((f,g) for f in neg for g in pos if f < g), None)
print("common separators (-f,-g), 0<f<g:", pair)
if pair:
    for f in pair:
        print(f, "coefficients of denominator^3 * G(-f), rows indexed by powers of a-1:",
              [vals(f)[i:i+5] for i in range(0,20,5)])
else:
    for name, fixed, free in [('a',u,v),('b',v,u)]:
        for t in (1,2,4,16,128):
            f = sp.Poly(D.eval(fixed,t-1),free)
            print(name,t,"disc at other parameter=1:",f.eval(0),
                  "roots for other parameter >=1:", f.count_roots(0,sp.oo))
```
