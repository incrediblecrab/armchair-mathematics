```python
from collections import Counter
import sympy as s

x = s.symbols("x")
def P(f):
    return s.Poly(f, x, domain=s.ZZ)

# Newton sums from the nonleading coefficients of a monic polynomial;
# each key is the distance of the coefficient from the leading term.
def sums(coeff, limit):
    out = [0]*(limit+1)
    for n in range(1, limit+1):
        out[n] = -sum(c*(n if j == n else out[n-j])
                      for j,c in coeff if j <= n)
    return out

S3 = sums([(1,1),(2,1)], 6000)
S12 = sums([(2,-1),(4,1)], 6000)
tally = Counter()
for p in s.primerange(7, 3000):
    k = (p+1)//2
    extra = p%24 in (5,19)
    j2 = 3 if extra else 1
    jp = 1 if p%4 == 3 else 2
    SN = sums([(1,1),(k,-1),(p,1),(p+1,1)], p*jp)
    def Hsum(j):
        return SN[j] - S3[j] - extra*S12[j]
    diff = tuple(Hsum(r*j)-Hsum(j) for r,j in ((2,j2),(3,1),(p,jp)))
    expected = (6 if extra else 2, -3,
                -2*p if jp == 1 else -(p*(p-5)*(p-7))//12)
    assert diff == expected
    assert all(v % (r*r) != 0 for r,v in zip((2,3,p),diff))
    tally[(extra,jp)] += 1
print("Three Newton-sum obstructions verified for every prime 7..2999:",
      sum(tally.values()), "primes; counts by (extra Phi12,j_p):", dict(tally))

# Symbolic p-th-power obstruction in the only branch needing index 2p.
# In -2p*[Y^(2p)]log N, first take the two log(1+Y^e) terms
# (subtracting S_2), then the first three powers of
# Y^k/((1+Y)(1+Y^p)). All higher powers start past 2p.
u = s.symbols("u", integer=True, positive=True)
p = 4*u+1
k = (p+1)/2
terms = [p, -4*p, p*p, -(2*p/3)*k*(k-1)/2]
assert s.expand(sum(terms) + p*(p-5)*(p-7)/12) == 0
print("For p=1 mod 4, symbolic S_(2p)-S_2 = -p*(p-5)*(p-7)/12.")

p = 31
N = P((1+x)*(1+x**p)-x**16)
H = N.exquo(P(x*x+x+1))
W = P(s.cyclotomic_poly(279,x)+s.cyclotomic_poly(558,x))
assert W == 2*H.compose(P(x**6))
a,b = P(2),P(x)
for n in range(2,17):
    a,b = b,P(x)*b-a
T = (a+b-P(1)).exquo(P(x+1))
assert H == T.transform(P(x*x+1),P(x))
print("p=31: degree W, degree H, degree T, T(1), T(2):",
      W.degree(),H.degree(),T.degree(),T.eval(1),T.eval(2))
for q in (2,3):
    _, fs = T.set_modulus(q).factor_list()
    print("T31 modulo",q,": irreducible factors as ascending coefficient strings:",
          [("".join(str(int(f.nth(j))%q) for j in range(f.degree()+1)),e)
           for f,e in fs])
for r,q,t in ((2,11,2),(3,31,11),(31,311,38)):
    v = (int(H.eval(t))%q,int(H.diff().eval(t))%q,pow(t,(q-1)//r,q))
    assert s.isprime(q) and (q-1)%r == 0 and v[0] == 0 and v[1] and v[2] != 1
    print("(r,q,t; H(t),H'(t),power residue mod q):",(r,q,t),v)

# The identity defining N assumes p is odd and different from 3.
# Check the direct cyclotomic formulas for the two degenerate primes.
for p in (2,3):
    for a,b in ((0,0),(1,0),(0,1),(1,1)):
        L = 3**a*p**b
        W = P(s.cyclotomic_poly(3*p*L,x)+s.cyclotomic_poly(6*p*L,x))
        expected = P(x**(4*L)-x**L+2 if p == 2 else 2*(x**(6*L)+1))
        assert W == expected
print("Degenerate-prime identities checked: p=2 gives x^(4L)-x^L+2;",
      "p=3 gives 2*(x^(6L)+1).")
```
