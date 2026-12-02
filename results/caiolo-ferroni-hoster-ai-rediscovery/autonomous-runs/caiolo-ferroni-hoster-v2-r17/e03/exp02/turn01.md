```python
from itertools import combinations, product
from math import comb
import sympy as s

q, m, z, x = s.symbols("q m z x")

def choose(n, k):
    return s.prod(n - j for j in range(k)) / s.factorial(k)

# Flags below rank 4 are chains of subsets of sizes at most 3.
def flags(n, J):
    count = 1
    for j in sorted(J, reverse=True):
        count *= choose(n, j)
        n = j
    return count

def beta(n, T):
    return sum((-1)**(len(T)-k) * flags(n, J)
               for k in range(len(T)+1) for J in combinations(T, k))

# Every complement in Theorem 4.9 contains rank 4. Splitting flag
# inclusion-exclusion there gives sum_H v(|H|) - v(|E|).
Slist = [(), (1,), (2,), (3,), (1,3)]
v = [s.factor(sum(beta(m, sorted({1,2,3} - set(S)))
                  for S in Slist if len(S) == k)) for k in range(3)]
L = s.factor(choose(q*q, 4) - q**4 * choose(q, 4))
A, B, C = [s.expand(q**4*f.subs(m,q) + L*f.subs(m,4) - f.subs(m,q*q))
           for f in v]
D = s.expand(B**2 - 4*A*C)
R = s.cancel(4*A*C/B**2)

print("v(m):", v)
print("L:", L)
print("factored A,B,C:", [s.factor(f) for f in (A,B,C)])
print("leading coefficients at degree 7:", [f.coeff(q,7) for f in (A,B,C)])
limit = s.limit(R, q, s.oo)
print("R limit, gap to 5/28:", limit, s.Rational(5,28)-limit)

def shifted_certificate(name, f):
    p = s.Poly(f.subs(q,z+5), z)
    coeff = list(reversed(p.all_coeffs()))
    print(name, "shift degree, constant, smallest coefficient:",
          p.degree(), coeff[0], min(coeff))
    return coeff[0] > 0 and min(coeff) >= 0

# A,C>0 and Gamma(-1)<0 put one gamma root on each side of -1.
for name, f in [("A", A), ("C", C), ("-Gamma(-1)", B-A-C)]:
    assert shifted_certificate(name, f)
# With B positive, R' has the sign of this polynomial.
der = s.expand((s.diff(A,q)*C + A*s.diff(C,q))*B - 2*A*C*s.diff(B,q))
print("strict increase certified:", shifted_certificate("B^3 R'/4", der))
for p in (5, 8, 25, 125):
    print("q, R:", p, R.subs(q,p))

# Independent q=5 check: enumerate the actual graphs and uncovered sets,
# then invert the characteristic kernel using Definitions 2.4, 2.8, 3.1.
p = 5
N = p*p
covered = set()
ng = 0
for a,b,c,d in product(range(p), repeat=4):
    graph = tuple(i*p + (((a*i+b)*i+c)*i+d) % p for i in range(p))
    for T in combinations(graph, 4):
        assert T not in covered
        covered.add(T)
    ng += 1
small = sum(T not in covered for T in combinations(range(N),4))
assert small == L.subs(q,p)

# Z[i,j] counts flats of type i below a fixed flat of type j.
# These type sums multiply by ordinary matrix multiplication under convolution.
rank = [0,1,2,3,4,4,5]
size = [0,1,2,3,4,p,N]
Z = s.eye(7)
for j in range(1,7):
    for i in range(min(j,4)):
        Z[i,j] = comb(size[j],i)
Z[4,6], Z[5,6] = small, ng
mu = Z.inv()
h = [s.Integer(1)]
for j in range(1,7):
    val = 0
    for i in range(j):
        revchi = sum(mu[i,k]*x**(rank[k]-rank[i])*Z[k,j]
                     for k in range(i,j+1))
        reduced = (-1)**(rank[j]-rank[i])*s.cancel(revchi/(x-1))
        val += h[i]*reduced
    h.append(s.expand(val))
gam = tuple(f.subs(q,p) for f in (A,B,C))
assert s.expand(gam[0]*(1+x)**4 + gam[1]*x*(1+x)**2 + gam[2]*x*x) == h[-1]
print("q=5: graphs, uncovered, gamma, discriminant, kernel H*:",
      ng, small, gam, D.subs(q,p), h[-1])
```
