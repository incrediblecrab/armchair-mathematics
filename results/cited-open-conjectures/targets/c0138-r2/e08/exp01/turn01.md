```python
from fractions import Fraction as F
from math import comb, factorial, gcd, isqrt
from sympy import integer_nthroot

r = 23
B = r**5
k, rem = divmod(B - 2, 9**5)
assert rem == 0 and k == 109
a, z = F(1, 5), F(2, B)
A, E, L = 30 * (B + 2), F(B, 240), F(2*r, B-2)
assert A < 200_000_000 and E > 8000 and L < 1
assert 200_000_000**3 < 8000**8 and A < E**2

def binom(x, j):
    b = F(1)
    for i in range(j):
        b *= (x-i) / (i+1)
    return b

def pade(n, sign):
    return [(-1)**j * comb(2*n-j, n) * binom(n+sign*a, j)
            for j in range(n+1)]

def ev(poly):
    return sum(c*z**j for j, c in enumerate(poly))

def v5fact(n):
    v = 0
    while n:
        n //= 5
        v += n
    return v

prev = None
for n in range(25):
    H, Q = pade(n, 1), pade(n, -1)
    S = 5**(n+v5fact(n))
    assert all((S*c).denominator == 1 for c in H+Q)
    f = [(-1)**j * binom(a, j) for j in range(2*n+2)]
    residual = [sum(Q[j]*f[i-j] for j in range(min(n,i)+1))
                - (H[i] if i <= n else 0) for i in range(2*n+2)]
    lead = (-1)**n * binom(n-a, 2*n+1)
    assert residual == [0]*(2*n+1) + [lead] and lead != 0
    h, g = ev(H), ev(Q)
    u, v = r*S*B**n*h, 9*S*B**n*g
    assert u.denominator == v.denominator == 1 and 0 < v <= 9*A**n
    eps = L/E**n
    assert (u-eps)**5 < k*v**5 < (u+eps)**5
    if prev is not None:
        hp, gp, lp = prev
        assert h*gp-hp*g == lp*comb(2*n,n)*z**(2*n-1) != 0
    prev = h, g, lead
print("Padé identities, adjacent determinants and exact error checks: n=0..24")
print("B, A, E, L:", B, A, E, L)

# For a nonseed hit, seed separation forces 2qL > 1. Take the
# least m with E^m >= 2qL. One of indices m,m+1 has nonzero
# determinant with p/q, and A^(m-1) <= E^(2m-2) < (2qL)^2.
# Hence q^(2/3) < C, or equivalently q^2 < C^3.
C = 72*A*A*L*L/(5*k)
cap = isqrt((C.numerator**3-1)//C.denominator**3)
assert cap**2 < C**3 <= (cap+1)**2
print("C, largest possible nonseed q, seed-separation lower bound q >",
      C, cap, 1/(2*L))

# Certify the CF prefix by identical quotients at both rational
# endpoints of an isolating interval, including the first q > cap.
scale = 10**60
lo, exact = integer_nthroot(k*scale**5, 5)
assert not exact and lo**5 < k*scale**5 < (lo+1)**5
x0, y0, x1, y1 = int(lo), scale, int(lo)+1, scale
p0, p1, q0, q1 = 0, 1, 1, 0
rows = []
while True:
    b0, d0 = divmod(x0, y0)
    b1, d1 = divmod(x1, y1)
    assert b0 == b1
    p, q = b0*p1+p0, b0*q1+q0
    if q > cap:
        print("first convergent above cutoff:", (p, q))
        break
    d = p**5-k*q**5
    M, P = min(p**5, k*q**5), abs(d)*p*k*q
    R = F(M**2, P**3)
    rows.append((p, q, d, gcd(p,k), R))
    x0, y0, x1, y1 = y0, d0, y1, d1
    p0, p1, q0, q1 = p1, p, q1, q
print("convergents (p,q,gcd(p,k),sign(M^2-P^3)):",
      [(p,q,g,(R>1)-(R<1)) for p,q,d,g,R in rows])
eligible = [row for row in rows if row[3] == 1 and row[0]*row[1] > 1]
print("maximum (p,q,d,gcd,R):", max(eligible, key=lambda row: row[4]))
print("hits:", [row for row in eligible if row[4] > 1])

# Uniform comparisons for all r >= the next progression term.
# A/(B-2) <= 31 and k >= B/(2*9^5) imply C <= K/r^3.
r1 = r + 2*9**5
K = F(576*31**2*9**5, 5)
assert 30*(B+2) <= 31*(B-2)
assert B >= 31*240**2  # gives A <= 31B <= (B/240)^2 at all larger r
assert K < r1**3
seed_R = F(9**7, 8*r**3*k)
assert seed_R < 1
print("r1, uniform bound C <= K/r1^3, seed maximum:",
      r1, K/r1**3, seed_R)
```
