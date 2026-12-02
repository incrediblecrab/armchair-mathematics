```python
import sympy as sp

F, A = 127, 0b0010101
def internal(s):
    return s & ((s >> 1) | ((s & 1) << 6))

types = sorted((s.bit_count() + m.bit_count(), s, m)
               for s in range(128) for m in range(127)
               if not (m & ~internal(F ^ s)))
up = [[] for _ in types]
for i, (r,s,m) in enumerate(types):
    for j in range(i+1, len(types)):
        q,t,k = types[j]
        if q > r and not (s & ~t or m & ~(internal(t) | k)):
            up[i].append((j, q-r, k & ~m))
print("type counts by rank:", [sum(t[0] == r for t in types) for r in range(8)], flush=True)

# Z(y)_{st}=y^d. The defining equation for H* is
# [(x Z(-x)-Z(-1))/(x-1)] H* = Z(-x).
def gamma(a,b):
    w = [a**((m&A).bit_count()) * b**((m&~A).bit_count()) for m in range(128)]
    def H(x):
        fac = [(-1)**d * sum(x**k for k in range(d+1)) for d in range(8)]
        h = [0]*len(types)
        for i in reversed(range(len(types))):
            h[i] = (-x)**(7-types[i][0]) - sum(
                fac[d]*w[m]*h[j] for j,d,m in up[i])
        return h[0]
    c0, c3 = H(0), -H(-1)
    assert c0 == (1+a)**3*(1+b)**4 - a**3*b**4
    U, V = H(1)-64*c0-c3, H(-2)-c0+8*c3
    c1, rem = divmod(U-V, 18)
    assert rem == 0
    c2, rem = divmod(U-16*c1, 4)
    assert rem == 0
    g = (c0,c1,c2,c3)
    assert H(2) == sum(c*2**i*3**(6-2*i) for i,c in enumerate(g))
    return g

grid = {(a,b): gamma(a,b) for a in range(1,5) for b in range(1,6)}
print("G(1,1), ascending coefficients:", grid[1,1], flush=True)

u,v,z = sp.symbols("u v z")
def vinv(k):
    return sp.Matrix(k,k,lambda i,j: int(i)**int(j)).inv()
L,R = vinv(4),vinv(5).T
C = []
for k in range(4):
    M = L*sp.Matrix(4,5,lambda i,j: grid[int(i)+1,int(j)+1][k])*R
    C.append(sp.Poly.from_dict({(i,j):M[i,j] for i in range(4) for j in range(5)},
                               (u,v),domain=sp.ZZ))
assert tuple(int(p.eval({u:4,v:6})) for p in C) == gamma(5,7)
d,c,b,a = C
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
co = list(map(int,D.coeffs()))
print("disc in u=a-1,v=b-1: bidegree, #nonzero, #negative, min nonzero, constant:",
      D.degree_list(),len(co),sum(t<0 for t in co),min(co),D.nth(0,0))
for i,p in enumerate(C):
    print("gamma",i,"rows u^0,...,u^3; columns v^0,...,v^4:",
          [[int(p.nth(h,j)) for j in range(5)] for h in range(4)])

# Look for a shorter certificate: uniform sign changes at two rational points.
from fractions import Fraction
qs = sorted({Fraction(p,q) for p in range(1,61) for q in range(1,41)},
            key=lambda f:(f.numerator+f.denominator,f.denominator))
terms = [tuple(int(h.nth(i,j)) for h in C) for i in range(4) for j in range(5)]
def signs(f):
    p,q = f.numerator,f.denominator
    return [h0*q**3-h1*p*q*q+h2*p*p*q-h3*p**3 for h0,h1,h2,h3 in terms]
ev = {f:signs(f) for f in qs}
neg = [f for f in qs if ev[f][0]<0 and max(ev[f])<=0]
pos = [f for f in qs if ev[f][0]>0 and min(ev[f])>=0]
pair = next(((f,g) for f in neg for g in pos if f<g),None)
print("separators (positive magnitudes):",pair)
if pair:
    for f in pair:
        print(f,"scaled constant, min, max:",ev[f][0],min(ev[f]),max(ev[f]))
for P in [(1,1),(4,5)]:
    g = sp.Poly(sum(k*z**i for i,k in enumerate(grid[P])),z)
    print(P,"disc:",g.discriminant(),"root intervals:",g.intervals(eps=sp.Rational(1,1000)))
if min(co)<0 and pair is None:
    for fix,free in [(u,v),(v,u)]:
        for t in (1,2,4,16,128,1024):
            h = sp.Poly(D.eval(fix,t-1),free)
            print(fix,t-1,"disc at free=0:",h.eval(0),"nonnegative root isolators:",
                  h.intervals(inf=0,eps=sp.Rational(1,100)))
```
