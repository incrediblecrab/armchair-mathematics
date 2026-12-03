```python
from math import comb

# R=(3^r), M=d+3-r. By the hook-content formula, the normalized
# Schur coefficient divided by q^E is F*K, where
# F=[a-2]! * (q^-E s_R(Y)) * [d] / ([2][M-1][M][M+1]).
# For r>=6, F is coefficientwise nonnegative: peel two rows off R.
# Their six contents give [M-2][M-1]^2[M]^2[M+1]. The extra hook
# denominator is [r-1][r]^2[r+1]^2[r+2]; cancel it and [2] against
# the distinct factorial indices r-1,r,2r,r+1,2r+2,r+2,2.
def box_product(widths):
    v = [1]
    for w in widths:
        out = []
        acc = 0
        for j in range(len(v)+w-1):
            if j < len(v):
                acc += v[j]
            if j >= w:
                acc -= v[j-w]
            out.append(acc)
        v = out
    return v

def kernel(r):
    a = 3*r-2
    d = 2*a
    M = d+3-r
    L, T = 2*r-1, 4*r-3
    summands = (
        (1, 0, (a+2,a-1,d+1,2,M-1,M,M+1)),
        (-1,L, (a,a,2,2,d,3,r,M-1,M+1)),
        (1, T, (a,a+1,r,r+1,3,2,d+1,M+1)),
        (1,T+2,(a,a+1,r,r-1,3,4,d-1,M-1)),
    )
    result = [0]*(27*r-13)
    for sign, delay, widths in summands:
        v = box_product(widths)
        assert 2*delay+len(v) == len(result)
        for j,c in enumerate(v,delay):
            result[j] += sign*c
    assert result == result[::-1]
    return result

negative = []
first_dip = None
positions = 0
for r in range(3,251):
    v = kernel(r)
    positions += len(v)
    if min(v) < 0 and len(negative) < 6:
        j = next(j for j,c in enumerate(v) if c < 0)
        negative.append((r,j,v[j],min(v)))
    half = v[:(len(v)+1)//2]
    if first_dip is None:
        first_dip = next(((r,j,half[j-1],half[j]) for j in range(1,len(half))
                          if half[j] < half[j-1]), None)
    if r in (3,6,12,50,250):
        print("r, K at first collision, at third onset, at center, minimum:",
              r,v[2*r-1],v[4*r-3],half[-1],min(v))
print("Full reduced kernels r=3..250; positions:",positions)
print("Negative kernel coefficients (not themselves counterexamples):",negative)
print("First decrease before center:",first_dip)

# Also test a uniform lower bound for the original two-term window.
# H1/(q^(1-r) H0) = [3][r](1-q^d)/(1-q^M), equal to
# [3][r] through offset 4r-4. Before multiplying by [a-2]! H0,
# the positive coefficient is P, the negative magnitude at most B.
def b3(x):
    return comb(x,3) if x >= 3 else 0

least = None
for r in range(3,251):
    for j in range(2*r-1,4*r-3):
        m = j-(2*r-1)
        P = b3(j+3)-b3(j+3-3*r)-b3(j+3-(3*r-3))
        B = 6*b3(m+3)
        assert 4*P > 3*b3(j+3) and b3(j+3) >= 8*b3(m+3)
        point = (P-B,r,j)
        least = point if least is None else min(least,point)
print("Minimum two-term lower bound P-B before the common positive factor:",least)
```
