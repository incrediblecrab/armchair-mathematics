```python
from fractions import Fraction
from math import factorial, isqrt, prod

def A(k):
    return 2**k * prod(range(1, 2*k, 2))

def vp(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v

def minkowski(n):
    T = 1
    for p in range(2, n+2):
        if all(p % j for j in range(2, isqrt(p)+1)):
            d = p-1
            while d <= n:
                T *= p**(n//d)
                d *= p
    return T

def family(p, q):
    s, m = (p-1)//2, q+1
    g, b = s*q, s*(q-2)-2
    assert b >= 2 and b + m*p == 3*g-3 + m+1
    K = max(p, b+2)

    # epsilon^2=4, t_p=A(p)*t. H_k=A(k)*R_k for the KdV
    # densities R_0=1, R_1=u. Store [t^r]H_k as an x-polynomial.
    H = [[{} for r in range(m+1)] for k in range(K+1)]
    H[0][0] = {0: 1}
    def grid():
        return [[0]*(m+1) for k in range(K+1)]
    c0, c1, c2, square = grid(), grid(), grid(), grid()
    c0[0][0] = square[0][0] = 1
    U = []
    for r in range(m+1):
        U.append({1: 1} if r == 0 else H[p][r-1])  # string: u=x+t*H_p
        for k in range(1, K+1):
            # Lenard: H_k' = 4u H_{k-1}' + 2u' H_{k-1} + 2H_{k-1}'''.
            num = {j-2: 2*j*(j-1)*(j-2)*v
                   for j, v in H[k-1][r].items() if j >= 3}
            for h in range(r+1):
                prev = H[k-1][r-h]
                for i, u in U[h].items():
                    for j, v in prev.items():
                        d = i+j
                        if d:
                            num[d] = num.get(d, 0) + (2*i+4*j)*u*v
            poly = {}
            for d, z in num.items():
                poly[d], rem = divmod(z, d)
                assert rem == 0

            if (k+(p-1)*r) % 3 == 0:
                # Fix integration constants at x=0 by the resolvent identity
                # H(z)^2=1+2z*(2uH(z)^2+2H(z)H(z)''-H(z)'^2).
                old = sum(c0[i][h]*c0[k-i][r-h]
                          for i in range(1, k) for h in range(r+1))
                assert old % 2 == 0
                c = 2*sum(U[h].get(0, 0)*square[k-1][r-h]
                          for h in range(r+1)) - old//2
                c += sum(4*c0[i][h]*c2[k-1-i][r-h]
                         - c1[i][h]*c1[k-1-i][r-h]
                         for i in range(k) for h in range(r+1))
                c0[k][r] = c
                square[k][r] = 2*c + old
                if c:
                    poly[0] = c
            H[k][r] = poly
            c1[k][r], c2[k][r] = poly.get(1, 0), poly.get(2, 0)

    # Omega_{1,b}=(2b+3)R_{b+2}-u R_{b+1}-(epsilon^2/6)R_{b+1}''.
    # Extract at x=0, restore labeled marks, then remove tau_1 by dilaton.
    z = (3*c0[b+2][m] - 8*c2[b+1][m]
         - 6*sum(U[h].get(0, 0)*c0[b+1][m-h] for h in range(m+1)))
    I = Fraction(z*factorial(m), 6*A(b+1)*A(p)**m * 4**g*(2*g+m-1))
    assert I > 0
    return g, b, I

for p, q in [(5, 6), (5, 25), (7, 7), (11, 11)]:
    g, b, I = family(p, q)
    if (p, q) == (5, 6):
        assert I == Fraction(12326907346048018047181, 652420790133719040)
    N = minkowski(2*g)*I
    assert N.denominator == 1
    w = vp(N.numerator, p)
    print(f"p={p} q={q} g={g} b={b} labeled_I={I}", flush=True)
    print(f"denom_exponent={vp(I.denominator,p)} predicted={q} "
          f"v_p(T*I)={w} excess_iff_below={vp(factorial(q),p)} "
          f"(T*I)/p^v_mod_p={(N.numerator//p**w)%p}", flush=True)
```
