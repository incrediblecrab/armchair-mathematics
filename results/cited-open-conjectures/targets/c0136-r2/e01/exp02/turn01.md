```python
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial

@cache
def A(g, t, z):
    # <tau_0^z tau_2^t tau_d>_g, with d forced by dimension.
    d = 3*g - 2 + z - t
    n = z + t + 1
    if d < 0 or 2*g - 2 + n <= 0:
        return Q(0)
    if g == 0:
        return Q(factorial(n - 3), 2**t * factorial(d))
    if z:
        # String at a zero; dilaton at a two that was lowered to one.
        v = A(g, t, z-1) if d else Q(0)
        if t:
            v += t * (2*g + z + t - 3) * A(g, t-1, z-1)
        return v
    if t == 0:
        return Q(1, 24**g * factorial(g))

    # Differentiate F_01 = F_00^2/2 + hbar*F_0000/12
    # at t copies of tau_2 and one distinguished tau_(d+1).
    rhs = A(g-1, t, 4) / 12
    for h in range(1, min(g, (t+1)//3) + 1):
        l = 3*h - 1  # dimension on the component without the distinguished mark
        rhs += comb(t, l) * A(h, l-1, 2) * A(g-h, t-l, 2)
    return rhs / (2*g + t) - t * (2*g + t - 2) * A(g, t-1, 0)

def v5(a):
    assert a != 0
    e = 0
    while a % 5 == 0:
        e += 1
        a //= 5
    return e

assert A(2, 1, 0) == Q(29, 5760)
for k in (1, 2):
    q = 5**k
    g, d = 2*q, 5*q - 2
    I = A(g, q, 0)
    scaled = 5**q * I
    residue = (scaled.numerator * pow(scaled.denominator, -1, 5)) % 5 if scaled.denominator % 5 else "not 5-integral"
    print(f"k={k}, g={g}, n={q+1}, degrees=(2 repeated {q} times, {d})")
    print("I =", I)
    print("v5(denom(I)) =", v5(I.denominator), "; 5^q I mod 5 =", residue,
          "; v5(T_2g) =", q + v5(factorial(q)), flush=True)
```
