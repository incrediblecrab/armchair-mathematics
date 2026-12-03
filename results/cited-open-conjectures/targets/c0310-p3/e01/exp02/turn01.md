```python
from fractions import Fraction
from math import factorial, prod

R, S, K = 40, 16, 8
N = S + 2 * (R - 1)

def moment(n):
    # P_{n+1,1}(1,t) = product of h + (n+1-h)t, modulo t^9.
    p = [1] + [0] * K
    for h in range(1, n + 1):
        for k in range(min(h, K), 0, -1):
            p[k] = h * p[k] + (n + 1 - h) * p[k - 1]
        p[0] *= h
    return p

def condense(left, middle, right, denominator):
    q = []
    for k in range(K + 1):
        v = sum(left[j] * right[k-j] - middle[j] * middle[k-j]
                for j in range(k + 1))
        v -= sum(denominator[j] * q[k-j] for j in range(1, k + 1))
        coefficient, remainder = divmod(v, denominator[0])
        assert remainder == 0
        q.append(coefficient)
    return q

harmonic = [Fraction(0)]
for j in range(1, N + 2):
    harmonic.append(harmonic[-1] + Fraction(1, j))

previous = [[1] + [0] * K for _ in range(N + 1)]
current = [moment(n) for n in range(N + 1)]
signs = [[0, 0, 0] for _ in range(K + 1)]  # negative, zero, positive
first_negative = None
increasing = tested = 0

for r in range(2, R + 1):
    next_row = [condense(current[s], current[s+1], current[s+2], previous[s+2])
                for s in range(len(current) - 2)]
    previous, current = current, next_row
    if r < 6:
        continue
    for s in range(S + 1):
        p = current[s]
        assert p[0] == prod(factorial(j) * factorial(s+j) for j in range(r))
        assert p[1] == p[0] * (r*(s+r)*(harmonic[s+r]-1) + r*(r-1)//2)
        tested += 1
        increasing += all(p[k] > p[k-1] for k in range(1, K + 1))
        for k, v in enumerate(p):
            signs[k][(v > 0) - (v < 0) + 1] += 1
            if v < 0 and first_negative is None:
                degree = r * (s + r - 1)
                first_negative = dict(r=r, s=s, I=list(range(r)), J=list(range(s, s+r)),
                                      a_power=degree-k, b_power=k, coefficient=v)
        if (r, s) == (6, 0):
            print("H(6,0) coefficients k=0,...,8:", p)

assert tested == 35 * 17
print("Minors tested:", tested)
print("Counts (negative, zero, positive) by k:", list(enumerate(signs)))
print("Minors strictly increasing from k=0 through k=8:", increasing)
print("First counterexample:", first_negative)
```
