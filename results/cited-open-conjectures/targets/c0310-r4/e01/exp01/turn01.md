```python
from functools import cache
from itertools import combinations, pairwise, permutations
from math import factorial, prod

bits = (2 * factorial(4) * 17**64).bit_length()
B = 1 << bits
fB = [prod(h + (n + 1 - h) * B for h in range(1, n + 1)) for n in range(17)]

def hankel_det(values):
    @cache
    def det(I, J):
        if len(I) == 1:
            return values[I[0] + J[0]]
        return sum((-1)**p * values[I[0] + j] * det(I[1:], J[:p] + J[p+1:])
                   for p, j in enumerate(J))
    return det

detB = hankel_det(fB)
det0 = hankel_det([factorial(n) for n in range(17)])
det1 = hankel_det([(n + 1)**n for n in range(17)])

def direct_coefficient(I, J, k):
    total = 0
    for perm in permutations(J):
        c = [1] + [0] * k
        for i, j in zip(I, perm):
            n = i + j
            for h in range(1, n + 1):
                for u in range(k, 0, -1):
                    c[u] = h * c[u] + (n + 1 - h) * c[u-1]
                c[0] *= h
        inversions = sum(x > y for x, y in combinations(perm, 2))
        total += (-1)**inversions * c[k]
    return total

print("B = 2**", bits, sep="")
for r in (3, 4):
    gaps = {I: tuple(y - x for x, y in pairwise(I))
            for I in combinations(range(9), r) if I[-1] - I[0] > r - 1}
    minors = coefficients = zeros = negatives = 0
    smallest = witness = None
    for I, J in combinations(gaps, 2):
        if gaps[I] == gaps[J]:
            continue
        S = sum(I) + sum(J)
        v = detB(I, J)
        digits = []
        for k in range(S + 1):
            c = v & (B - 1)
            if c >= B // 2:
                c -= B
            v = (v - c) >> bits
            digits.append(c)
            if c < 0 and witness is None:
                assert direct_coefficient(I, J, k) == c
                witness = (I, J, S, k, c)
        assert v == 0 and digits == digits[::-1]
        assert digits[0] == det0(I, J) and sum(digits) == det1(I, J)
        minors += 1
        coefficients += S + 1
        zeros += digits.count(0)
        negatives += sum(c < 0 for c in digits)
        m = min(digits)
        if smallest is None or m < smallest[0]:
            smallest = (m, I, J, S, digits.index(m))
    assert minors == {3: 2821, 4: 7029}[r]
    print(f"{r=} {minors=} {coefficients=} {zeros=} {negatives=}")
    print("minimum (coefficient,I,J,S,k):", smallest)
    print("first negative (I,J,S,k,coefficient):", witness)
```
