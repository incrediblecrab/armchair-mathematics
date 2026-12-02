```python
from fractions import Fraction
from itertools import permutations, product
from math import comb, prod
from sympy import Poly, factorint, symbols

# Determine whether the simultaneous signed cycle tests for ell <= 7
# certify an actual Frobenius conjugacy class in the compositum.
D4 = [(i*a, j*b) for a,b in permutations((1,2))
      for i,j in product((1,-1), repeat=2)]
def compose(g,h):
    return tuple((1 if x > 0 else -1)*g[abs(x)-1] for x in h)
def conjugate(g,h):
    inv = next(i for i in D4 if compose(i,g) == (1,2))
    return compose(compose(g,h),inv)
def swap(g):
    return 1 if abs(g[0]) == 1 else -1
def orientation(g):
    return swap(g)*(1 if g[0]*g[1] > 0 else -1)

neg_one, rotation = (-1,2), (2,-1)
for g in D4:
    assert conjugate(g,neg_one) == (neg_one if swap(g)==1 else (1,-2))
    assert conjugate(g,rotation) == (rotation if orientation(g)==1 else (-2,1))

def kernel(n):
    return prod(int(p) for p,e in factorint(n).items() if e%2)
def squareclass(x):
    return kernel(x.numerator*x.denominator)
def coeff(r):
    return [(-1)**j * comb(r,j) * comb(2*r-2*j,r)
            for j in range(r//2+1)]

# For a row with two nonzero pairs +/-a,+/-b, swap acts on a^2-b^2,
# and the product of the pair signs acts on ab. The orientation character
# therefore acts on their product. Compute the quadratic subfields.
chars = {}
for r in (4,5):
    A,B,C = coeff(r)
    disc, norm = B*B-4*A*C, Fraction(C,A)
    chars[r] = (kernel(disc), squareclass(norm), squareclass(disc*norm))
    print("r, squareclasses for swap, pair signs, orientation:", r, chars[r])
assert chars[4][2] == 14
assert (chars[4][0],chars[5][2],kernel(chars[4][0]*chars[5][2])) == (30,6,5)

# For ell=5 only the orientation of the P4 rotation is ambiguous.
# For ell=7 only the negated P4 pair and the P5 rotation orientation
# are ambiguous; P6 is central negation. The independent squareclasses
# 30 and 6 give all four possible simultaneous conjugations, since K/Q
# is Galois and restriction to Q(sqrt(30),sqrt(6)) is onto.
X = symbols("X")
for ell,p,c in [(3,5,3),(5,47,5),(7,239,7)]:
    R, m = ell-1, (p-1)//2
    F = Poly(X**m+1, X, modulus=p)
    B = F
    I = 0
    certificate = 1
    prefix = []
    factors = []
    for r in range(m+1):
        q = Poly.from_list(coeff(r), X, modulus=p).mul_ground(pow(2,-r,p))
        d = F.gcd(q)
        I += d.degree()
        B = B.exquo(B.gcd(d))
        certificate = certificate*int(q.eval(c)) % p
        if 2 <= r <= R:
            prefix.append((r,[a for a in range(1,p) if d.eval(a)==0]))
            f = q.compose(Poly(X**2,X,modulus=p))
            fac = f.factor_list()[1]
            assert all(e==1 for g,e in fac)
            factors.append((r,sorted(g.degree() for g,e in fac)))
        if r == R:
            prefix_counts = (I,I-(m-B.degree()),B.degree())
    assert pow(c,m,p)==p-1 and certificate
    print(dict(ell=ell,p=p,nonzero_P_factor_degrees=factors,
               prefix_nonresidue_roots=prefix, prefix_I_W_U=prefix_counts,
               full_I_W_U=(I,I-(m-B.degree()),B.degree()),
               witness_c_product=(c,certificate)))
```
