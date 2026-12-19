```python
from fractions import Fraction
from itertools import combinations
from math import factorial, prod
from hashlib import sha256
import sys

sys.set_int_max_str_digits(0)

def verify_minimum(L, expected_floor):
    s = L*L
    J = (s, s+1, s+L, s+L+2, s+2*L+3)
    S = sum(J) + 10
    w = 12*(S+1)
    B = 1 << w
    mask = (1 << (10*w)) - 1

    # Every coefficient of every permutation product is bounded by its
    # value at 1, at most (max(J)+5)^S. Even 120 such bounds are < B/2.
    assert 2*factorial(5)*(max(J)+5)**S < B
    def entry(n):
        c = [1] + [0]*9
        for h in range(1, n+1):
            u = n+1-h
            for k in range(min(h, 9), 0, -1):
                c[k] = h*c[k] + u*c[k-1]
            c[0] *= h
        return sum(v << (k*w) for k, v in enumerate(c))

    C = {n: entry(n) for n in {i+j for i in range(5) for j in J}}
    A = [[C[i+j] for j in J] for i in range(5)]
    def mul(x, y):
        return x*y & mask
    def minor2(i, p, q):
        return (mul(A[i][p], A[i+1][q]) - mul(A[i][q], A[i+1][p])) & mask

    pairs = list(combinations(range(5), 2))
    tail = {(p,q): minor2(3, p, q) for p,q in pairs}
    det = 0
    for p,q in pairs:
        a,b,c = [j for j in range(5) if j not in (p,q)]
        minor3 = (mul(A[2][a], tail[b,c]) - mul(A[2][b], tail[a,c])
                  + mul(A[2][c], tail[a,b])) & mask
        term = mul(minor2(0, p, q), minor3)
        det += term if (p+q) % 2 else -term
    diag = 1
    for i in range(5):
        diag = mul(diag, A[i][i])

    def digit9(x):
        v = ((x + (1 << (9*w-1))) >> (9*w)) % B
        return v if 2*v < B else v-B

    assert det % B == prod(factorial(j) for j in J)*prod(J[q]-J[p] for p,q in pairs)
    r = Fraction(digit9(det), digit9(diag))
    assert 10**35*r.numerator // r.denominator == expected_floor
    a, b = str(r.numerator), str(r.denominator)
    print("L", L, "reduced numerator/denominator digits", len(a), len(b),
          "SHA256 of ASCII numerator/denominator",
          sha256((a+'/'+b).encode('ascii')).hexdigest(),
          "floor(reciprocal)", r.denominator//r.numerator, flush=True)

for L, f in [(24,17129721685436920368), (32,582969327231827876),
             (48,4795825437620150)]:
    verify_minimum(L, f)
```
