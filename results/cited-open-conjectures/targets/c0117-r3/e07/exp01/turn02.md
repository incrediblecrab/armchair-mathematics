```python
from fractions import Fraction
from math import factorial, isqrt

# Complete the small-m bridge for the proposed universal constant C=18.
# ln(2m) >= b*(56/81) + 2*(2m-2**b)/(2m+2**b), b=floor(log2(2m)),
# by retaining positive terms in 2*atanh(t) for each logarithm.
print("m J first_w dominance_persists C18_covers_first_w")
for m in range(2, 16):
    v = m - 1
    J = isqrt(4*m - 1) + 1
    E, K = (J-1)*(J+2), 2*v*factorial(v)
    def wins(w):
        return J**(2*w) > K*(J-1)**(2*w)*(w+J)**E

    # Scan to obtain an exact first cutoff without assuming monotonicity.
    w = 4*m
    while not wins(w):
        w += 1
    persists = J**2 * (w+J)**E > (J-1)**2 * (w+J+1)**E
    b = (2*m).bit_length() - 1
    ell = b*Fraction(56,81) + Fraction(2*(2*m-2**b), 2*m+2**b)
    covered = w*w < 18**2 * m**3 * ell**2
    assert persists and covered
    print(m, J, w, persists, covered)

# Distinguish a failure of the sufficient inequality from a failure of the
# conjecture. At m=3,n=163, C=17 already demands the former inequality:
# sqrt(3)<7/4 and ln(6)<9/5, the latter by the positive exponential series.
assert sum(Fraction(9,5)**k/factorial(k) for k in range(7)) > 6
assert 17*3*Fraction(7,4)*Fraction(9,5) < 163
m, w, J = 3, 163, 4
K, E = 4*factorial(2), 18
print("m=3,n=163: sufficient inequality holds:",
      J**(2*w) > K*(J-1)**(2*w)*(w+J)**E)
```
