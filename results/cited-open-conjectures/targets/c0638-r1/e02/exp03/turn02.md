```python
from math import comb, factorial
from time import monotonic

# All bounds use integer arithmetic. For each of the four cumulative
# determinants, retain its exact fixed-size first inclusion-exclusion term
# and bound the omitted part before taking successive differences.
def split(lo, hi, ratio):
    # Return P,Q,T: P/Q is the product of the ratios and T/Q is the
    # sum of prefix products, including the empty but not the full product.
    if hi - lo == 1:
        p, q = ratio(lo)
        return p, q, q
    mid = (lo + hi) // 2
    p, q, t = split(lo, mid, ratio)
    a, b, c = split(mid, hi, ratio)
    return p*a, q*b, t*b + p*c

def first_term(n, j, fac):
    # N_j counts particles lambda_i-i >= j; LIS <= j iff N_j = 0.
    # Return n! (1-E_n N_j). By (3.15), n! E_n N_j is the sum
    # of U_0,...,U_r: coefficient extraction introduces another 1/(1-v).
    r = n-j-1
    def ratio(e):
        d = n-r+e
        return (-(r-e)*(2*d)*(2*d-1),
                (d+1)**2*(e+1)*(2*d-1-e))
    _, q, t = split(0, r+1, ratio)
    expectation, rem = divmod(factorial(r)*comb(n, j+1)**2*t, q)
    assert rem == 0
    return fac - expectation

B = 80
D = 1 << B

def bessel_digit(h, s):
    # Approximate D*J_s(2h) by an integer with absolute error <= 2.
    # The only errors are the explicitly checked alternating remainder
    # and one floor; this is not floating-point Bessel evaluation.
    R = 3*h + 100
    p, q, t = split(0, R, lambda i: (-h*h, (i+1)*(s+i+1)))
    num, den = h**s, factorial(s)*q
    assert D*num*abs(p) <= den and R > h
    return D*num*t // den

def cdf_bounds(n, j, fac, v):
    low = first_term(n, j, fac)
    # Htilde[a,b] = v[a+b]/D, or zero past the cutoff.
    # Compute tr(Htilde^2) and tr(Htilde^4) with common scales removed.
    L = len(v)
    tr2 = sum((i+1)*x*x for i, x in enumerate(v))
    tr4 = 0
    for d in range(L):
        dot = block = 0
        for i in range(L-1-d, -1, -1):
            dot += v[i]*v[i+d]
            block += dot*dot
        tr4 += (1 if d == 0 else 2)*block
    e2num = tr2**2-tr4
    assert e2num >= 0

    # On the radius-2 Bessel contour |J_s(2h)| <= exp(3h/2)/2^s
    # <= 2^(3h-s). Cutting after s=3h+B and using the digit bounds
    # gives ||H-Htilde||_HS <= dn/D, including the infinite tail.
    dn = 3*(L+1)
    assert 2*tr2 <= D**2 and 10*dn <= D
    # Both HS norms are <1. From e2(H^2)=((tr H^2)^2-tr H^4)/2,
    # telescoping products gives |e2(H^2)-e2(Htilde^2)| <= 4*dn/D.
    #
    # At size n the omitted term is E_n[(N_j-1)_+]. This statistic
    # increases along Plancherel growth. Pois(n) puts >=1/2 of its mass
    # at sizes >=n (pair n-1-i with n+i). Thus the fixed-size omitted
    # term is <=2 E_Pois[binom(N_j,2)] = 2 e2(H^2), by the particle
    # kernel of (2.6). Only this error bound, not the gap, is Poissonized.
    err = fac*(e2num + 8*dn*D**3)//D**4
    return max(0, low), min(fac, low+err)

def ceildiv(a, b):
    return -((-a)//b)

for m in (3, 4, 5, 6):
    start = monotonic()
    h = m**3
    n, k = h*h, 2*h
    fac = factorial(n)
    v = [bessel_digit(h, s) for s in range(k-1, 3*h+B+1)]
    A = [cdf_bounds(n, k-2+i, fac, v[i:]) for i in range(4)]
    P = [(b[0]-a[1], b[1]-a[0]) for a, b in zip(A, A[1:])]
    assert all(0 < lo <= hi <= fac for lo, hi in P)
    (a, A1), (b, B1), (c, C1) = P
    gl, gu = b*b-A1*C1, B1*B1-a*c
    S = 10**12
    scaled = (S*m**4*gl//fac**2, ceildiv(S*m**4*gu, fac**2))
    relative = (S*gl//b**2, ceildiv(S*gu, B1**2))
    masses = [(S*m*lo//fac, ceildiv(S*m*hi, fac)) for lo, hi in P]
    if m == 3:
        # Cross-check against the independent full Toda coefficient extraction.
        assert scaled[0]*1000 <= 5113514135491 < scaled[1]*1000
        assert relative[0]*1000 <= 92521704680163 < relative[1]*1000
    print("m,n,k:", m, n, k, "| certified positive:", gl > 0,
          "\n  intervals in units of 10^-12:",
          "\n  m*p for k-1,k,k+1:", masses,
          "\n  G/P_center^2:", relative, "\n  m^4*G/(n!)^2:", scaled,
          "\n  seconds:", round(monotonic()-start, 1), flush=True)
```
