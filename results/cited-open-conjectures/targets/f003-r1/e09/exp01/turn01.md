```python
from itertools import chain
from math import gcd, prod
import numpy as np

def eye(n):
    return np.eye(n, dtype=np.int64)

def power(A, k, p):
    B = eye(len(A))
    A = A % p
    while k:
        if k & 1:
            B = B @ A % p
        A = A @ A % p
        k //= 2
    return B

def proj(A, p):
    A = A % p
    s = next(int(x) for x in A.flat if x)
    return A * pow(s, -1, p) % p

def peq(A, B, p):
    return np.array_equal(proj(A, p), proj(B, p))

def inv(A, p):
    n = len(A)
    B = np.hstack((A % p, eye(n)))
    for i in range(n):
        j = next(j for j in range(i, n) if B[j, i])
        B[[i, j]] = B[[j, i]]
        B[i] = B[i] * pow(int(B[i, i]), -1, p) % p
        col = B[:, i].copy()
        col[i] = 0
        B = (B - col[:, None] * B[i]) % p
    assert np.array_equal(B[:, :n], eye(n))
    return B[:, n:]

def char3(A, p):
    a,b,c,d,e,f,g,h,i = map(int, A.flat)
    return ((a+e+i) % p, (a*e+a*i+e*i-b*d-c*g-f*h) % p,
            (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)) % p)

# A mixed-order outer twist in PGL_3(67), with Sylow orders 49 and 31 in PSL.
q = 67
m = q*q + q + 1
I = eye(3)
R = np.array([[0,0,2],[1,0,0],[0,1,0]], dtype=np.int64)
z = pow(2, (q-1)//3, q)
assert z != 1                          # t^3-2 is irreducible
F = np.diag([1, z, z*z % q])          # field Frobenius on 1,t,t^2
assert char3(F,q)[2] == 1
g = power(F, 2, q)

for a,b,c in chain(((a,1,0) for a in range(q)),
                   ((a,b,1) for a in range(q) for b in range(q))):
    A = (a*I + b*R + c*(R@R)) % q
    if all(not peq(power(A,m//r,q), I,q) for r in (3,7,31)):
        break
else:
    raise AssertionError("no projective Singer generator")
assert peq(power(A,m,q), I,q) and m == 3*49*31
assert pow(char3(A,q)[2], (q-1)//3, q) != 1
assert [s for s in range(1,q) if char3(s*A,q)==char3(A,q)] == [1]
# Thus C_PGL([A]) is the linear field centralizer modulo scalars, i.e. <[A]>.
print("PGL_3(67): generator coefficients", (a,b,c), "A", A.tolist(),
      "order", m, "g", g.tolist())

def fusion_exponents(Y, d):
    # Scalar-adjusted characteristic polynomials bound PGL fusion from above.
    # Actual determinant-one conjugators certify every retained exponent in PSL.
    chars = {char3(s*Y,q) for s in range(1,q)}
    upper = {k for k in range(1,d) if gcd(k,d)==1
             and char3(power(Y,k,q),q) in chars}
    lower = set()
    for j in range(3):
        h = power(F, (-j)%3, q)
        k = pow(q,j,d)
        assert char3(h,q)[2] == 1 and peq(Y@h, h@power(Y,k,q), q)
        lower.add(k)
    assert upper == lower
    return sorted(lower)

orderT = q**3 * (q**3-1) * (q**2-1) // gcd(3,q-1)
for p, s in ((7,49), (31,31)):
    assert orderT % s == 0 and orderT % (s*p) != 0
    P = power(A, m//s, q)
    assert pow(char3(P,q)[2], (q-1)//3, q) == 1
    w = power(P, s//p, q)
    imageP = fusion_exponents(P, s)
    imageW = fusion_exponents(w, p)
    assert sorted(k%p for k in imageP) == imageW and len(imageP)==len(imageW)
    v = power(w, q%p, q)
    assert peq(w@g, g@v, q) and not peq(w,v,q) and peq(A@v,v@A,q)
    print("p", p, "Sylow order", s, "normalizer exponents", imageP,
          "exponents on order-p subgroup", imageW,
          "w", proj(w,q).tolist(), "g^-1 w g", proj(v,q).tolist())

# Check the obstruction directly against the row x*y=yxy^-1:
# the output [gAg^-1] needs a column in gH conjugate to [A].
B = g.copy()
short = 0
for j in range(m):
    short += int(peq(power(B,3,q), I,q))
    B = B @ A % q
assert short == m and m > 3
print("elements of gH cubing to projective identity:", short,
      "of", m, "; row preimages of [gAg^-1]: 0")

def jordan_certificate(r, p):
    U = eye(r) + np.eye(r, k=-1, dtype=np.int64)
    V = power(U,4,p)
    # Column j is ((1+t)^4-1)^j in F_p[t]/t^r, scaled by 2^(1-r).
    D = np.empty_like(U)
    v = eye(r)[:,0]
    for j in range(r):
        D[:,j] = v
        v = (V-eye(r)) @ v % p
    D = D * pow(2,1-r,p) % p
    assert not np.any(np.triu(D,1)) and prod(map(int,D.diagonal())) % p == 1
    assert np.array_equal(D@U % p, V@D % p)
    assert np.array_equal(power(U,p,p), eye(r))
    if r > 1:
        assert not peq(U,V,p)
    return U, D

primes = (5,7,11,13,17,19,23,29,31,37,41,43)
for p in primes:
    for r in range(1,p+1):
        jordan_certificate(r,p)
print("Jordan blocks checked:", sum(primes), "; nonidentity:", sum(primes)-len(primes),
      "; block sizes 1..p for", primes)

# A graph twist: alpha=[A]theta, theta(M)=M^-T, w=alpha^2.
p, r = 7, 4
U, D = jordan_certificate(r,p)
Z, I = np.zeros_like(U), eye(r)
A = np.block([[Z,I],[U,Z]])
theta = lambda M: inv(M,p).T
w = A @ theta(A) % p
K = np.block([[theta(D),Z],[Z,D]])     # K=g^-1 in SL_8(7)
v = power(w,4,p)
assert np.array_equal(power(w,p,p), eye(2*r)) and not peq(w,v,p)
assert np.array_equal(K@w % p, v@K % p)
assert np.array_equal(v@A % p, A@theta(v) % p)  # v centralizes alpha itself
conj_alpha = (K@A % p) @ K.T % p
odd_power_hits = [2*j+1 for j in range(p)
                  if peq(conj_alpha, power(w,j,p)@A, p)]
assert not odd_power_hits
print("PSL_8(7) graph twist: order(alpha)=14, order(w)=7, g^-1 w g=w^4 in H;",
      "D", D.tolist(), "; odd powers equal to g^-1 alpha g:", odd_power_hits)
```
