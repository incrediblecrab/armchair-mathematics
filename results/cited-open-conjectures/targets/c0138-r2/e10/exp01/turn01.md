```python
from fractions import Fraction as F
from math import comb, gcd, isqrt

a = F(1, 4)

def bc(x, j):
    y = F(1)
    for i in range(j):
        y = y * (x-i) / (i+1)
    return y

def poly(n, t):
    return [(-1)**j * comb(2*n-j, n) * bc(n+t, j) for j in range(n+1)]

def mul(f, g):
    h = [F(0)] * (len(f)+len(g)-1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            h[i+j] += x*y
    return h

def ev(f, z):
    v = 0
    for x in reversed(f):
        v = v*z+x
    return v

for n in range(17):
    Q, H = poly(n, -a), poly(n, a)
    assert all((8**n*c).denominator == 1 for c in Q+H)
    ell = (-1)**n * bc(n-a, 2*n+1)
    assert 0 < abs(ell) <= 1/F(4*4**n)
    f = [(-1)**j*bc(a, j) for j in range(2*n+14)]
    residual = mul(Q, f)
    for j, c in enumerate(H):
        residual[j] -= c
    assert not any(residual[:2*n+1])
    c = ell
    for j in range(13):
        assert residual[2*n+1+j] == c
        c *= (n+1+j)*(n+1-a+j)/((2*n+2+j)*(j+1))
    det = [x-y for x, y in zip(mul(poly(n+1, a), Q), mul(poly(n+1, -a), H))]
    assert det == [0]*(2*n+1) + [comb(2*n+2, n+1)*ell]
    for r in (3, 5, 7, 9, 11, 13, 15, 101):
        B = r**4
        k, A, E, L = (B-1)//16, 32*(B+1), (B-1)//2, F(r, 4*(B-1))
        v = 2*(8*B)**n * ev(Q, F(1,B))
        u = r*(8*B)**n * ev(H, F(1,B))
        eps = L/E**n
        assert u.denominator == v.denominator == 1 and 0 < v <= 2*A**n
        assert 0 < u-eps and (u-eps)**4 <= k*v**4 <= (u+eps)**4
print("Exact Pade coefficients, 13 tail terms, determinants, scaling and bounds passed for n=0..16.")

def cf(u, v):
    p0, p1, q0, q1 = 0, 1, 1, 0
    while v:
        t, w = divmod(u, v)
        u, v = v, w
        p0, p1, q0, q1 = p1, t*p1+p0, q1, t*q1+q0
        yield p1, q1

def convergents(k, cap):
    bits = 64
    while True:
        t = 1 << bits
        lo = isqrt(isqrt(k*t**4))
        assert lo**4 < k*t**4 < (lo+1)**4
        rows = []
        for x, y in zip(cf(lo,t), cf(lo+1,t)):
            if x != y:
                break
            if x[1] > cap:
                return rows, x
            rows.append(x)
        bits *= 2

def values(k, p, q):
    d = p**4-k*q**4
    M, P = min(p**4, k*q**4), abs(d)*p*k*q
    return d, M, P, F(M*M, P**3)

for r in range(3, 18, 2):
    B = r**4
    k, A, E, L = (B-1)//16, 32*(B+1), (B-1)//2, F(r,4*(B-1))
    C3 = A**6*(2*L)**7/k**3
    assert A**3 < E**7
    print("r", r, "A^6(2L)^7/k^3 versus 1:", (C3>1)-(C3<1))
    if r >= 15:
        assert C3 < 1
        continue
    if r == 3:
        print("r=3: A^6 =", A**6, "E^13 =", E**13)
        assert A**6 < E**13
        cutoff = A**12*(2*L)**13/k**6
    else:
        assert A < E**2
        cutoff = A**6*(2*L)**6/k**3
    cap = (cutoff.numerator-1)//cutoff.denominator
    rows, nxt = convergents(k, cap)
    tested = [(p,q,values(k,p,q)[3]) for p,q in rows if gcd(p,k)==1 and p*q>1]
    assert all(R < 1 for p,q,R in tested)
    print("  k", k, "q_cap", cap, "denominators", [q for p,q in rows],
          "first excluded", nxt, "admissible", len(tested),
          "max R", max(tested, key=lambda x:x[2]) if tested else None)

# Distinguish exceeding the seed's gain from exceeding 3/2, by an exact separator.
r = 101
k = (r**4-1)//16
_, M0, P0, _ = values(k,r,2)
assert M0**10 < P0**9
for p,q in convergents(k,10**40)[0]:
    if q <= 2 or gcd(p,k) != 1:
        continue
    d,M,P,R = values(k,p,q)
    if M**10 > P**9:
        print("Later gain beats seed but not 3/2: r,k,p,q,d,M,P =",r,k,p,q,d,M,P,
              "; seed M,P =", M0,P0, "; separator 9/10")
        assert R < 1
        break
```
