```python
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd, prod
from sympy import divisors, factorint, totient, symbols, factor

target = F(89, 325)
max_d = 32
fields = [q for q in range(2, 129) if len(factorint(q)) == 1]

# Coefficients of prod_{i>=1}(1-z/Q^i)^m, via its logarithmic derivative.
@cache
def coeff(Q, m, n):
    if n == 0:
        return F(1)
    return -F(m, n) * sum(coeff(Q, m, n-k) / (Q**k-1)
                          for k in range(1, n+1))

def delta(d, q):
    m = q-1
    gl = sum(coeff(q, m, k) for k in range(d+1))
    # Filter the degree-d term by determinant. A character of order r
    # changes the product to prod_i(1-z^r/q^(ir))^(m/r).
    return gl + sum(int(totient(r))*coeff(q**r, m//r, d//r)
                    for r in divisors(gcd(d, m)) if r > 1)

def psl_order(d, q):
    return q**(d*(d-1)//2)*prod(q**i-1 for i in range(2, d+1))//gcd(d,q-1)

# Independent enumeration at both proposed minimizers. F4 uses x^2+x+1.
def enumerate_plane(q):
    def mul(a, b):
        v = 0
        while b:
            if b & 1:
                v ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= 0b111 if q == 4 else 0b11
        return v
    T = [[mul(a,b) for b in range(q)] for a in range(q)]
    def det(a,b,c,d,e,f,g,h,i):
        return T[a][T[e][i]^T[f][h]] ^ T[b][T[d][i]^T[f][g]] ^ T[c][T[d][h]^T[e][g]]
    size = der = 0
    for a,b,c,d,e,f,g,h,i in product(range(q), repeat=9):
        if det(a,b,c,d,e,f,g,h,i) != 1:
            continue
        size += 1
        der += all(det(a^s,b,c,d,e^s,f,g,h,i^s) != 0 for s in range(1,q))
    z = gcd(3,q-1)
    assert size % z == der % z == 0
    assert size//z == psl_order(3,q) and F(der,size) == delta(3,q)
    return (q*q+q+1, der//z, size//z, F(der,size))

for q in (2,4):
    print("direct degree, D, |PSL|, delta:", q, enumerate_plane(q))
    print("without determinant filter:", sum(coeff(q,q-1,k) for k in range(4)))

values = {(d,q): delta(d,q) for q in fields for d in range(2,max_d+1)
          if (d,q) not in ((2,2),(2,3))}
assert all((p*psl_order(d,q)).denominator == 1 for (d,q),p in values.items())
for (d,q),p in values.items():
    if d in (2,3):
        t = (q**d-1)//(q-1)
        assert p == (1-F(gcd(d,q-1),t))/d
best = min(values.values())
print("grid size, minimum, minimizers, gap:", len(values), best,
      [pair for pair,p in values.items() if p == best], best-target)
print("below target:", [pair for pair,p in values.items() if p < target])
print("q=2, d=3..7:", [str(values[d,2]) for d in range(3,8)])

q = symbols("q")
p1,p2,p3 = [(q-1)/(q**k-1) for k in (1,2,3)]
s3 = factor(1-p1+(p1**2-p2)/2-(p1**3-3*p1*p2+2*p3)/6)
print("symbolic degree-three truncation:", s3, "; excess over 2/7:", factor(s3-F(2,7)))

# Rigorous rational enclosures of the fixed-field limits; the signed
# coefficients of a single Euler product alternate with decreasing magnitude.
scale = 10**12
for q in (2,3,4,8,32,128):
    lo = sum(coeff(q,1,k) for k in range(10))
    hi = lo + coeff(q,1,10)
    a, b = scale*lo**(q-1), scale*hi**(q-1)
    print("limit times 10^12, enclosing integers:", q,
          a.numerator//a.denominator, -(-b.numerator//b.denominator))
```
