```python
from functools import lru_cache
from math import comb
import sympy as sp

x = sp.Symbol("x")

@lru_cache(None)
def gaussian(d, a, q):
    if a < 0 or a > d:
        return 0
    num = den = 1
    for i in range(a):
        num *= q**(d-i)-1
        den *= q**(i+1)-1
    return num // den

def projective_flags(q, N, rank=7, coalesce=True):
    @lru_cache(None)
    def alpha(d, n, S):
        if not S:
            return 1
        s, T = S[-1], S[:-1]
        return sum(gaussian(d,a,q)*comb(n,s-a)*alpha(a,s-a,T)
                   for a in range(min(d,s)+1) if 0 <= s-a <= n)
    result = []
    c = q**6 * comb(N,4)
    for mask in range(1 << (rank-1)):
        S = tuple(i+1 for i in range(rank-1) if mask >> i & 1)
        v = alpha(6,N,S)
        if coalesce and rank == 7 and 6 in S:
            v += c*(alpha(3,4,S[:-1])-alpha(3,4,S))
        result.append(v)
    return result

def dual_gamma(alpha, rank, augmented=False):
    beta = list(alpha)
    for bit in range(rank-1):
        for mask in range(1 << (rank-1)):
            if mask >> bit & 1:
                beta[mask] -= beta[mask ^ (1 << bit)]
    gamma = [0]*((rank if augmented else rank-1)//2+1)
    full = (1 << (rank-1))-1
    for mask in range(1 << (rank-1)):
        if mask & (mask << 1):
            continue
        if not augmented and mask >> (rank-2) & 1:
            continue
        gamma[mask.bit_count()] += beta[full ^ mask]
    return gamma

def expand_gamma(g, degree):
    return sp.Poly(sum(c*x**i*(1+x)**(degree-2*i) for i,c in enumerate(g)),x)

def cubic_disc(g):
    a,b,c,d = (list(g)+[0]*4)[:4]
    return b*b*c*c - 4*a*c**3 - 4*b**3*d + 18*a*b*c*d - 27*a*a*d*d

print("C(q,q^3), dual Chow:")
for q in [2,3,4,5,7,11,17,31,64,149,512,1024]:
    g = dual_gamma(projective_flags(q,q**3),7)
    D = cubic_disc(g)
    coeff = list(reversed(expand_gamma(g,6).all_coeffs()))
    defects = [coeff[i]**2-coeff[i-1]*coeff[i+1] for i in range(1,6)]
    print(q, "gamma signs", [sp.sign(v) for v in g],
          "discriminant sign", sp.sign(D),
          "log-concave", all(v >= 0 for v in defects))
    if D < 0:
        print("FOUND gamma =",g)
        print("H coefficients ascending =", coeff)
        print("discriminant =",D)
        break
```
