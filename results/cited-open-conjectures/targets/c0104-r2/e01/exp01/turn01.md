```python
from functools import cache
from itertools import combinations
from math import factorial, prod

@cache
def c(n, t):
    return prod(h*t + n + 1 - h for h in range(1, n + 1))

def determinant(A):
    n = len(A)
    sign, previous = 1, 1
    for k in range(n - 1):
        p = next((i for i in range(k, n) if A[i][k]), None)
        if p is None:
            return 0
        if p != k:
            A[k], A[p] = A[p], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = pivot*A[i][j] - A[i][k]*A[k][j]
                A[i][j], rem = divmod(num, previous)
                assert rem == 0
        previous = pivot
    return sign*A[-1][-1]

def coefficients(r, s, g):
    I = tuple(range(r))
    J = (*range(s, s + r - 1), s + r - 1 + g)
    S = sum(I) + sum(J)

    def value(t):
        return determinant([[c(i+j, t) for j in J] for i in I])

    diffs = [value(t) for t in range(S + 1)]
    newton = []
    for k in range(S + 1):
        v, rem = divmod(diffs[0], factorial(k))
        assert rem == 0
        newton.append(v)
        diffs = [b-a for a, b in zip(diffs, diffs[1:])]

    p = [newton[-1]]
    for k in range(S - 1, -1, -1):
        p = ([newton[k] - k*p[0]] +
             [p[j-1] - k*p[j] for j in range(1, len(p))] + [p[-1]])

    assert p == p[::-1]
    assert p[0] == prod(factorial(j) for j in J)*prod(v-u for u, v in combinations(J, 2))
    check = 0
    for v in reversed(p):
        check = check*(S + 1) + v
    assert check == value(S + 1)
    return p

assert coefficients(2, 0, 0) == [1, 3, 1]
positive = zero = negative = increasing = minors = 0
minimum = mixed_minimum = witness = None
for r in range(3, 11):
    for s in (0, 3, 8):
        for g in (0, 3, 7):
            p = coefficients(r, s, g)
            S = len(p) - 1
            minors += 1
            increasing += all(p[k] < p[k+1] for k in range(S//2))
            for k, v in enumerate(p):
                record = (v, r, s, g, k, S-k)
                positive += v > 0
                zero += v == 0
                negative += v < 0
                if minimum is None or record < minimum:
                    minimum = record
                if 0 < k < S and (mixed_minimum is None or record < mixed_minimum):
                    mixed_minimum = record
                if v < 0 and witness is None:
                    witness = record
            if (r, s, g) == (3, 0, 0):
                print("r=3,s=g=0, coefficients in ascending a-degree:", p)
            if (r, s, g) == (10, 8, 7):
                print("largest case: S =", S, "central coefficient =", p[S//2])

print("minors, positive, zero, negative:", minors, positive, zero, negative)
print("strictly increasing to the middle:", increasing, "of", minors)
print("records are (coefficient,r,s,g,a-degree,b-degree)")
print("minimum:", minimum, "minimum mixed:", mixed_minimum, "first negative:", witness)
```
