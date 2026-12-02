```python
from fractions import Fraction
from functools import cache
from math import comb, factorial, isqrt

G, degree = 21, 68

@cache
def H(k, z):
    # H_g = S^2 F_g for k unit marks and, if z > 0, one distinguished mark.
    n, S = k + int(z > 0), k + z
    if n == 1:
        return tuple(Fraction(S**(3*g), 24**g * factorial(g)) for g in range(G+1))

    if z:
        # Put the distinguished mark on the right, then count both orders.
        splits = [(2*comb(k, i), H(i, 0), H(k-i, z)) for i in range(1, k+1)]
    else:
        splits = [(comb(k, i), H(i, 0), H(k-i, 0)) for i in range(1, k)]

    out = []
    for g in range(G+1):
        split = sum(m * sum(a[h]*b[g-h] for h in range(g+1))
                    for m, a, b in splits)
        prev = S**3 * out[g-1] if g else 0
        out.append((prev + 6*S*split) / (12*(2*g+n-1)))
    assert out[0] == S**(n-1)
    return tuple(out)

T = 1
for p in range(2, 44):
    if all(p % d for d in range(2, isqrt(p)+1)):
        e = 42 // (p-1)
        while e:
            T *= p**e
            e //= p
unit, rem = divmod(T, 7**8)
assert rem == 0 and unit % 7

def scaled_value(z):
    v = T * H(7, z)[G] / (7+z)**2
    assert v.denominator == 1
    return v.numerator

# Interpolate T_42 F(z) in the Newton basis at 1,...,69.
diff = [scaled_value(z) for z in range(1, degree+2)]
coeff = [0]*(degree+1)
basis = [1]
for r in range(degree+1):
    c, rem = divmod(diff[0], factorial(r))
    assert rem == 0
    for i, b in enumerate(basis):
        coeff[i] += c*b
    diff = [y-x for x, y in zip(diff, diff[1:])]
    basis = [a-(r+1)*b for a, b in zip([0]+basis, basis+[0])]

assert sum(c*70**i for i, c in enumerate(coeff)) == scaled_value(70)
assert coeff[-1] * 24**G * factorial(G) == T  # seven string reductions

degrees = [5+7*j for j in range(8)]
print("distinguished exponents:", degrees)
print("7^8 [z^d]F mod 7:", [coeff[d]*pow(unit, -1, 7) % 7 for d in degrees])
print("7^8 [z^d]F mod 49:", [coeff[d]*pow(unit, -1, 49) % 49 for d in degrees])
```
