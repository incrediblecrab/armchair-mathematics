```python
from functools import cache
from math import comb
from sympy import Poly, symbols, ZZ

s = symbols("s")
def P(a):
    return Poly(a, s, domain=ZZ)

zero, one, p = P(0), P(1), P(s + 2)

@cache
def G(n, j):
    if j < 0 or j > n:
        return zero
    if j == 0 or j == n:
        return one
    return G(n - 1, j - 1) + p**j * G(n - 1, j)

def reduced_cubic(k):
    def Z(i, j):
        if i:
            return G(7 - i, j - i)
        if j in (0, 7):
            return one
        return k*p**(6-j)*G(5, j-1) + p**(2*(7-j))*G(5, j-2)

    # Last column of S H = B; lists are in ascending powers of x.
    h = {7: [one]}
    for i in reversed(range(7)):
        d = 7 - i
        row = [zero]*d + [(-1)**d * Z(i, 7)]
        for j in range(i + 1, 8):
            w = (-1)**(j-i) * Z(i, j)
            for m, coeff in enumerate(h[j]):
                term = w*coeff
                for a in range(j-i+1):
                    row[m+a] -= term
        assert row[-1].is_zero
        h[i] = row[:-1]

    rem = h[0].copy()
    gamma = []
    for i in range(4):
        g = rem[i]
        gamma.append(g)
        for j in range(7-2*i):
            rem[i+j] -= comb(6-2*i, j)*g
    assert all(v.is_zero for v in rem)
    return gamma  # descending coefficients of R

A, B = reduced_cubic(P(2)), reduced_cubic(p+1)
def disc(a, b, c, d):
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

for prime in (2, 3, 5):
    for k in (2, prime+1):
        R = tuple(int(g.eval(prime-2)) for g in (A if k == 2 else B))
        print("p,k,R,disc:", prime, k, R, disc(*R), flush=True)

# The cubic is affine in k. Its endpoints are A and B; every admissible
# interior cubic is a positive scalar multiple of A + u B for u >= 0.
# Compute [u^j]disc(A+uB) in ZZ[s], s=p-2, without interpolation.
D = [zero]*5
for scale, indices in ((1,(1,1,2,2)), (-4,(0,2,2,2)), (-4,(1,1,1,3)),
                       (-27,(0,0,3,3)), (18,(0,1,2,3))):
    row = [P(scale)]
    for i in indices:
        nxt = [zero]*(len(row)+1)
        for j, v in enumerate(row):
            nxt[j] += v*A[i]
            nxt[j+1] += v*B[i]
        row = nxt
    D = [v+w for v,w in zip(D,row)]

for j, f in enumerate(D):
    coeffs = list(reversed(f.all_coeffs()))
    print("u-degree, s-degree, constant, least coefficient, negative powers:",
          j, f.degree(), coeffs[0], min(coeffs),
          [i for i,c in enumerate(coeffs) if c < 0])
print("strict positivity certificate for the whole family:",
      all(f.eval(0) > 0 and min(f.all_coeffs()) >= 0 for f in D))
```
