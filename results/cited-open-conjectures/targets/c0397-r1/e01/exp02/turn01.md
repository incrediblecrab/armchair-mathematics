```python
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import gcd
import sys

sys.set_int_max_str_digits(0)
W = 13
zero = (0,) * W

def insert(a, d, L):
    # a[j] = [x^(d-j)] f; return [x^(d+1-j)] D_L f.
    return tuple((L - d + j) * a[j] +
                 ((d + 2 - j) * a[j-1] if j else 0) for j in range(W))

def scaled_sums(a, d):
    g = gcd(*a)
    b = [v // g for v in a]
    q = b[0]
    # The monic polynomial for the scaled roots q*r has coefficient c[j].
    c = [1] + [b[j] * q**(j-1) for j in range(1, W)]
    t = [d]
    for j in range(1, W):
        t.append(-j*c[j] - sum(c[m]*t[j-m] for m in range(1, j)))
    return q, t

def minor_function(t):
    @cache
    def det(R, C):
        n = len(R)
        if n == 1:
            return t[R[0] + C[0]]
        if n == 2:
            a, b = R
            u, v = C
            return t[a+u]*t[b+v] - t[a+v]*t[b+u]
        return sum((-1)**j * t[R[0]+v] * det(R[1:], C[:j]+C[j+1:])
                   for j, v in enumerate(C))
    return det

def floor_log2_ratio(a, b):
    e = a.bit_length() - b.bit_length()
    below = a < (b << e) if e >= 0 else (a << -e) < b
    return e - int(below)

def scan():
    # row[r] is A_{k,k-r} in descending order, zero-padded.
    row = [(1,) + zero[1:], (1, 1) + zero[2:], zero, zero]
    elem, fac = [1, 1, 0, 0], 1
    counts = [[0, 0] for _ in range(4)]  # positive, zero
    previous = None
    directions = {-1: 0, 0: 0, 1: 0}
    samples = {}
    for k in range(2, 257):
        new = [zero] * 4
        for r in range(min(k, 3) + 1):
            d, L = k+r-2, 2*k+r-2
            a = row[r]
            if r:
                retained = insert(row[r-1], d-1, L-1)
                a = tuple(x+y for x, y in zip(a, retained))
            new[r] = insert(a, d, L)
        row = new
        fac *= k
        for r in range(3, 0, -1):
            elem[r] += k*elem[r-1]
        assert all(row[r][0] == fac*elem[r] for r in range(4))
        if k == 3:
            assert row[3][:6] == (36, 460, 1065, 603, 75, 1)
        if k == 7:
            assert (row[3][0], row[3][9]) == (9878400, 35)
        if k < 25:
            continue

        q, t = scaled_sums(row[3], k+2)
        det = minor_function(t)
        for h in range(4):
            for size in range(1, 5):
                for I in combinations(range(4), size):
                    J = tuple(h+i for i in I)
                    v = det(J, J)  # q^(2*sum(J)) times the requested minor
                    if v < 0:
                        print("NEGATIVE: k, i, h, local indices =", k, k-3, h, I)
                        print("exact original determinant =", Fraction(v, q**(2*sum(J))))
                        print("top 13 coefficients, descending =", row[3])
                        return
                    counts[h][int(v == 0)] += 1

        # A scale-independent trend: det(H_3) / product(diag(H_3)).
        J = (3, 4, 5, 6)
        num, den = det(J, J), t[6]*t[8]*t[10]*t[12]
        if num > 0 and den > 0:
            if k in (25, 64, 128, 256):
                samples[k] = floor_log2_ratio(num, den)
            if previous is not None:
                a, b = previous
                diff = num*b - a*den
                directions[(diff > 0) - (diff < 0)] += 1
            previous = num, den
        else:
            previous = None
        det.cache_clear()
    print("Completed k=25..256 inclusive.")
    print("By h=0,1,2,3, counts [positive, zero]:", counts)
    print("Total nonempty principal minors tested:", sum(map(sum, counts)))
    print("floor(log2(det(H_3)/product(diag(H_3)))):", samples)
    print("Consecutive normalized-det changes (-1,0,+1):", directions)

scan()
```
