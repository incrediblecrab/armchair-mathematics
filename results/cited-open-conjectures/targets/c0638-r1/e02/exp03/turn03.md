```python
from math import comb, factorial
from time import monotonic

B = 72
D = 1 << B
S = 10**12

def ceildiv(x, y):
    return -((-x)//y)

def split(a, b, ratio):
    if b-a == 1:
        p, q = ratio(a)
        return p, q, q
    c = (a+b)//2
    p, q, t = split(a, c, ratio)
    u, v, w = split(c, b, ratio)
    return p*u, q*v, t*v+p*w

def first_cdf(h, j):
    # Enclose D*(1-E_n N_j) without forming n!, where N_j counts
    # particles at positions >=j. Summing (3.15) gives the coefficients
    # of (1-v)^{-1} times the generating polynomial for U_r.
    n, K = h*h, j+1
    r = n-K
    def ratio(e):
        d = K+e
        return (-(r-e)*2*d*(2*d-1),
                (d+1)**2*(e+1)*(2*d-1-e))
    scale = D*comb(n, K)
    f = factorial(K)
    end = min(r+1, 8*h+80)
    while True:
        p, q, t = split(0, end, ratio)
        # For e>=end every subsequent absolute ratio is bounded by
        # 4n/((K+end+1)(end+1)); hence the alternating tail lies
        # between zero and its first term.
        assert end == r+1 or 4*n <= (K+end+1)*(end+1)
        den = f*q
        lo = scale*(t+min(p, 0))//den
        hi = ceildiv(scale*(t+max(p, 0)), den)
        if hi-lo <= 2:
            return D-hi, D-lo
        assert end < r+1
        end = min(r+1, 2*end)

def bessel_digits(m):
    h = m**3
    bottom = 2*h-1
    top = 2*h+ceildiv((B+4)*m, 2)
    guard = 1 << (4*(top-bottom+5))
    W = D*guard
    def seed(s):
        end = 3*h + W.bit_length() + 80
        p, q, t = split(0, end, lambda e: (-h*h, (e+1)*(s+e+1)))
        a, b = W*h**s, factorial(s)*q
        assert a*abs(p) <= b and end > h
        return a*t//b
    x, y = seed(top), seed(top+1)
    ex = ey = 2
    out = []
    for s in range(top, bottom-1, -1):
        assert ex < guard
        out.append(x//guard)
        x, y = s*x//h-y, x
        ex, ey = ceildiv(s*ex, h)+ey+1, ex
    return out[::-1]

def correction_cap(m, v):
    # Upper bound, in units of 1/D, for E_n[(N_j-1)_+].
    # Monotonicity in size and Pr(Pois(n)>=n)>=1/2 bound this by
    # twice the Poissonized second factorial moment E[binom(N_j,2)].
    L = len(v)
    tr2 = sum((i+1)*a*a for i, a in enumerate(v))
    tr4 = 0
    for d in range(L):
        dot = block = 0
        for i in range(L-1-d, -1, -1):
            dot += v[i]*v[i+d]
            block += dot*dot
        tr4 += (1 if d == 0 else 2)*block
    # The Bessel contour of radius exp(2/m) bounds |J_s(2h)| by
    # exp(3-2(s-2h)/m), since 2h*(sinh(2/m)-2/m)<3 for m>=3.
    # Beyond top+r (r>=1), the scaled digits are bounded by 2^(-2r/m).
    # In squared HS norm the tail is at most 2*m*L+2*m^2 in digit
    # units (group r into blocks of m); retained digit errors are <=2.
    assert L >= m
    dn = 4*(L+1)
    assert 2*tr2 < D*D and 10*dn < D and tr4 <= tr2**2
    # Both HS norms are below 1. The error in twice e2(H^2) is
    # <= 8*||H-Htilde||_HS, by telescoping the two trace products.
    return ceildiv(tr2**2-tr4 + 8*dn*D**3, D**3)

start = monotonic()
for m in (3, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20):
    h = m**3
    n, k = h*h, 2*h
    v = bessel_digits(m)
    A = [first_cdf(h, j) for j in range(k-2, k+2)]
    cap = [correction_cap(m, v[i:]) for i in range(4)]
    # For every shape, (N_j-1)_+ is nonincreasing in j. Consequently
    # taking successive CDF differences can only decrease the first-term
    # mass, and by at most the earlier CDF's correction.
    P = [(A[i+1][0]-A[i][1]-cap[i], A[i+1][1]-A[i][0])
         for i in range(3)]
    assert all(0 < lo <= hi < D for lo, hi in P)
    (a, A1), (b, B1), (c, C1) = P
    gl, gu = b*b-A1*C1, B1*B1-a*c
    scaled = S*m**4*gl//D**2, ceildiv(S*m**4*gu, D**2)
    rel = S*gl//b**2, ceildiv(S*gu, B1**2)
    if m == 3:
        assert scaled[0]*1000 <= 5113514135491 < scaled[1]*1000
        assert rel[0]*1000 <= 92521704680163 < rel[1]*1000
    print("m,n,k", (m,n,k), "strictly positive" if gl > 0 else "unresolved",
          "intervals * 10^12: m^4 G/(n!)^2", scaled,
          "G/P_center^2", rel,
          "three m*p", [(S*m*lo//D, ceildiv(S*m*hi, D)) for lo,hi in P],
          "elapsed", round(monotonic()-start, 1), flush=True)
    if monotonic()-start > 165:
        break
```
