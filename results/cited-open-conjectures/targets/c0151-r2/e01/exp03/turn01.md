```python
from itertools import combinations
from math import comb
import sympy as s

# Join comparison: T is the proposed bound for the joined graph.
a, b, r, q = s.symbols("a b r q", positive=True)
T = (a+b)*(1-1/(r+q))
u, v = a*(1-1/r), b*(1-1/q)
det = s.factor((T-u)*(T-v)-a*b)
assert s.factor(det - (r+q-1)*(q*a-r*b)**2/(r*q*(r+q)**2)) == 0
print("join: det(TI-M) =", det, "; det(M) =", s.factor(u*v-a*b))

# Identify every positive nonprincipal eigenvalue of C7 exactly.
x = s.symbols("x")
A = s.Matrix(7, 7, lambda i,j: int((i-j) % 7 in (1,6)))
f = s.Poly(x**3+x**2-2*x-1, x)
p = s.factor(A.charpoly(x).as_expr())
assert s.expand(p - (x-2)*f.as_expr()**2) == 0
intervals = [(-2,-1), (-1,0), (1,s.Rational(3,2))]
assert all(f.count_roots(lo,hi) == 1 for lo,hi in intervals)
print("C7 charpoly =", p, "; cubic root intervals =", intervals)
k, z = s.symbols("k z")
gap = (7*k-s.Rational(7,2))**2 - ((7*k-5)**2+2*k*z**2)
print("join of k copies: squared gap =", s.expand(gap),
      "; lower bound using z < 3/2:", s.expand(gap.subs(z,s.Rational(3,2))))

# Count internal and crossing edges from the definition of the cube square.
for d in (4,5,6):
    V = range(2**d)
    parts = [[v for v in V if pred(v.bit_count())] for pred in
             (lambda w:w<=1, lambda w:w==2, lambda w:w>=3)]
    def edge(i,j):
        return 1 <= (i^j).bit_count() <= 2
    sizes = [len(P) for P in parts]
    internal = [s.Rational(2*sum(edge(i,j) for i,j in combinations(P,2)), len(P)**2)
                for P in parts]
    crossing = [s.Rational(sum(edge(i,j) for i in P for j in Q),len(P)*len(Q))
                for P,Q in combinations(parts,2)]
    c2 = s.Rational(d,d+1)**2
    assert max(crossing) <= c2
    if d == 4:
        polys = [s.factor(s.Matrix([[int(edge(i,j)) for j in P] for i in P])
                          .charpoly(x).as_expr()) for P in parts]
        print("d=4 block charpolys:", polys)
    else:
        assert max(internal[1:]) <= c2
    # Walsh character of weight j: sum its signs over weight-1 and weight-2 steps.
    eig = [((d-2*j)**2 + 2*(d-2*j)-d)//2 for j in range(d+1)]
    sp = sum(comb(d,j)*ev**2 for j,ev in enumerate(eig) if ev>0)
    print("d =",d,"sizes =",sizes,"internal 2m/n² =",internal,
          "cross e/(ab) =",crossing,"s+ =",sp,"ball-based bound² =",4**d*c2)

# All d >= 6: R is the remaining size, D is the full degree.
d, h = s.symbols("d h", integer=True, nonnegative=True)
L = d*(d-1)/2
D = d*(d+1)/2
R = 2**d-1-d-L
F = R-2*D
inc = s.simplify(F.subs(d,d+1)-2*F)
assert F.subs(d,6) == 0
print("R-2D at 6 =",F.subs(d,6),"; induction remainder at d=6+h =",
      s.expand(inc.subs(d,6+h)))
for name, bound in [("layer 2",2*(d-2)/L), ("rest",s.Rational(1,2)),
                    ("ball crossings",3/(d+1)), ("layer 2 to rest",6/L)]:
    num, den = s.fraction(s.factor(d**2/(d+1)**2-bound))
    P, Q = [s.Poly(w.subs(d,6+h),h) for w in (num,den)]
    assert all(t>=0 for t in P.all_coeffs()+Q.all_coeffs())
    assert P.eval(0)>0 and Q.eval(0)>0
    print(name, ": numerator of c²-bound at d=6+h =",P.as_expr())
```
