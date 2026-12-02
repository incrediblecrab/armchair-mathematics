```python
from fractions import Fraction
from math import factorial, prod
import sys

sys.set_int_max_str_digits(0)
K, R = 8, 12
one = (1,) + (0,) * K

def moment(n):
    # P_{n+1,1}(t,1) modulo t^9, from (8.1).
    c = list(one)
    for h in range(1, n + 1):
        b = n + 1 - h
        for k in range(min(h, K), 0, -1):
            c[k] = b * c[k] + h * c[k - 1]
        c[0] *= b
    return tuple(c)

def bareiss_entry(pivot, entry, left, top, divisor):
    # (pivot*entry - left*top)/divisor in Q[t]/(t^9).
    q = []
    for k in range(K + 1):
        num = sum(pivot[h] * entry[k-h] - left[h] * top[k-h]
                  for h in range(k + 1))
        num -= sum(divisor[h] * q[k-h] for h in range(1, k + 1))
        v, rem = divmod(num, divisor[0])
        assert rem == 0
        q.append(v)
    return tuple(q)

positive = zero = negative = 0
for s in (32, 64, 128, 256):
    moments = [moment(n) for n in range(s, s + 2*R - 1)]
    A = [[moments[i+j] for j in range(R)] for i in range(R)]
    prev = one
    H = [Fraction(0)]
    for n in range(1, s + R):
        H.append(H[-1] + Fraction(1, n))
    for j in range(R):
        r = j + 1
        D = A[j][j]  # Bareiss pivot is the leading order-r determinant.
        assert D[0] == prod(factorial(i) * factorial(s+i) for i in range(r))
        if r in (4, 8, 12):
            assert D[1] == D[0] * sum((2*i+s+1)*H[s+i] - s for i in range(r))
            signs = ''.join('+' if v > 0 else '-' if v < 0 else '0' for v in D[1:])
            positive += signs.count('+')
            zero += signs.count('0')
            negative += signs.count('-')
            print(f"s={s} r={r} signs(k=1..8)={signs}", flush=True)
            for k, v in enumerate(D[1:], 1):
                if v < 0:
                    print("HIT (s,r,k,b-exponent,coefficient):",
                          s, r, k, r*(s+r-1)-k, v, flush=True)
            if min(D) > 0:
                k = min(range(1, K+1), key=lambda h: Fraction(D[h], D[h-1]))
                print("  smallest adjacent ratio: k =", k, "floor =", D[k] // D[k-1])
            if (s, r) == (32, 4):
                print("  exact [a^8 b^132] =", D[8])
        for i in range(j+1, R):
            for l in range(i, R):
                A[i][l] = A[l][i] = bareiss_entry(D, A[i][l], A[i][j], A[j][l], prev)
        prev = D

print("Directly computed edge coefficients (+,0,-):", positive, zero, negative)
```
