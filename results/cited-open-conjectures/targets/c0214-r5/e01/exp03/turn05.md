```python
from fractions import Fraction
from math import comb

# For the seed family, test a polynomial recurrence whose right side has
# only nonnegative terms. Use enough integer t to certify every coefficient.
M = 100
max_t = 3*M - 2

def apply_H(v):
    t = len(v)
    left = 0
    right = sum((t-b)*z for b, z in enumerate(v))
    w = []
    for b, z in enumerate(v):
        left += (b+1)*z
        right -= (t-b)*z
        w.append((t-b)*left + (b+1)*right)
    return w

# lambda_i=2m+1-2i, mu_i=max(2m-2-2i,0), for i=1,...,m.
# The first m-1 rows have three cells; the last cell lies below the
# preceding middle cell. For fixed middle entries b,c of neighboring
# rows, the shared constraints contribute H[b,c]=(1+min(b,c))*(t-max(b,c)).
# The two endpoint factors are e[b]=t-b and g[b]=(b+1)*(t-b).
for t in range(max_t+1):
    e = list(range(t, 0, -1))
    v = [(b+1)*(t-b) for b in range(t)]
    assert [2*z for z in apply_H([1]*t)] == [(t+1)*z for z in v]
    F = [0, t]
    for m in range(2, M+1):
        f = sum(a*b for a, b in zip(e, v))
        rhs = (2*(1+t)*(m-1+t)*F[m-1]
               + (1+t)**2 * sum(F[i]*F[m-i] for i in range(1, m)))
        assert 4*(2*m-1)*f == rhs, (t, m)
        F.append(f)
        if m < M:
            v = apply_H(v)
    if t in (1, 2, 3):
        print("t =", t, "seed count =", F[5])

# Symbolic derivation: H=(1+t) K^{-1}, K=tridiag(-1,2,-1).
# By reflection symmetry of H and g and the identity checked above,
# e^T H^(m-2) g = 1^T H^(m-1) 1.
# G=sum_{m>=1} F_m x^(m-1) is therefore the sum of the entries of
# (I-xH)^(-1)1. The Dirichlet recurrence for that vector, with ghost
# entries 1 at 0 and t+1, gives G=tan((t+1)z)/tan(z)-1,
# where s=sin(z)^2=(1+t)x/4. Differentiating gives
# G+2s(1-s)dG/ds=t+(1+t)s(2G+G^2), precisely the recurrence tested.
print("Polynomial recurrence certified for m=2..100 at", max_t+1,
      "points; maximum degree on either side:", max_t)
a = Fraction(1)
for m in range(2, M+1):
    a *= Fraction(m-1, 2*(2*m-1))
    assert a == Fraction(2, m*comb(2*m, m))
print("Linear coefficients from the recurrence: seed =", Fraction(2, 5*comb(10,5)),
      "; m=100:", a)
```
