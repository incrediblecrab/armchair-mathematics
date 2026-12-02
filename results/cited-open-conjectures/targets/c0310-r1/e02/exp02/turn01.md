```python
from fractions import Fraction
from functools import lru_cache
from math import factorial
import sys

N = 4096
degree = [0]
H = Fraction(0)
shifts = set(range(257)) | {2**j for j in range(9, 13)}
for s in range(1, N + 1):
    H += Fraction(1, s)
    k = (3 * H.numerator) // H.denominator
    if k != degree[-1]:
        shifts.update((s - 1, s))
    degree.append(k)

@lru_cache(maxsize=24)
def moment(n, k):
    v = [1] + [0] * k
    for h in range(1, n + 1):
        u = n + 1 - h
        for j in range(min(h, k), 0, -1):
            v[j] = u * v[j] + h * v[j - 1]
        v[0] *= u
    return v

def cofactor_term(w, x, y, z, v, k):
    # [t^k] w*(x*y-z*v), with the inner products truncated at k.
    return sum(w[k-j] * sum(x[i]*y[j-i] - z[i]*v[j-i]
                            for i in range(j+1)) for j in range(k+1))

samples = {0, 1, 7, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096}
counts = [0, 0, 0]
positive = 0
smallest = largest = None
Q = 10**9
print("s k bitlength(D) floor(10^9 * (D/B)/edge) floor(10^9 * s * ((D/B)/edge-1))")
for s in sorted(shifts):
    k = degree[s]
    a, b, c, d, e, f = [moment(s+j, k) for j in range(6)]
    A = cofactor_term(f, a, c, b, b, k)
    B = cofactor_term(d, a, e, b, d, k)
    C = cofactor_term(c, b, e, c, d, k)
    D = A + C - B
    assert min(A, B, C) > 0
    edge_num = (s+2)*(s+3)
    B0 = d[0]*(a[0]*e[0] - b[0]*d[0])
    D0 = (f[0]*(a[0]*c[0] - b[0]**2)
          + c[0]*(b[0]*e[0] - c[0]*d[0]) - B0)
    assert D0 == 6*factorial(s)*factorial(s+1)*factorial(s+3)
    assert D0*edge_num == 2*B0
    num, den = edge_num*D, 2*B
    cmp = (num > den) - (num < den)
    counts[cmp+1] += 1
    positive += D > 0
    if smallest is None or num*smallest[1] < smallest[0]*den:
        smallest = (num, den, s, k)
    if largest is None or num*largest[1] > largest[0]*den:
        largest = (num, den, s, k)
    if s in samples:
        print(s, k, D.bit_length(), Q*num//den, Q*s*(num-den)//den, flush=True)
    if s in (1, 7) or D <= 0:
        sys.set_int_max_str_digits(0)
        print("exact (s,k,A,B,C,D):", s, k, A, B, C, D, flush=True)
    if D < 0:
        break
print("tested, strictly positive, ratio below/equal/above edge:",
      sum(counts), positive, counts)
for name, (num, den, s, k) in (("minimum", smallest), ("maximum", largest)):
    print(name, "at (s,k)", s, k, "floor(10^9 * normalized margin)", Q*num//den)
```
