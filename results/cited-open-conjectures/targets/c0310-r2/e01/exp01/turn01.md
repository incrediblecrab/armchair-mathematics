```python
from itertools import combinations
from math import comb, factorial, prod

def moment(n):
    c = [1]
    for h in range(1, n + 1):
        q = [h * v for v in c] + [0]
        for k, v in enumerate(c):
            q[k + 1] += (n + 1 - h) * v
        c = q
    assert sum(c) == (n + 1) ** n
    return c

C = [moment(n) for n in range(18)]
previous = {(): [1]}
first_negative = None
print("r minors with_2plus_internal_gaps half_coeffs negative zero minimum LR_covered_ordered_minors")

for r in range(1, 7):
    current = {}
    multigap = inspected = negative = zero = 0
    minimum = None
    for J in combinations(range(13), r):
        D = r * (r - 1) // 2 + sum(J)
        f = [0] * (D + 1)
        for p, j in enumerate(J, 1):
            g = previous[J[:p - 1] + J[p:]]
            sign = (-1) ** (r + p)
            for u, x in enumerate(C[r - 1 + j]):
                sx = sign * x
                for v, y in enumerate(g):
                    f[u + v] += sx * y
        current[J] = f

        # At t=0, factor j! from each column; the remaining rows
        # evaluate monic rising factorials of degrees 0,...,r-1.
        assert f[0] == prod(factorial(j) for j in J) * prod(
            v - u for u, v in combinations(J, 2)
        )
        assert f == f[::-1]
        multigap += sum(v > u + 1 for u, v in zip(J, J[1:])) >= 2
        for k in range(D // 2 + 1):
            c = f[k]
            inspected += 1
            negative += c < 0
            zero += c == 0
            if minimum is None or c < minimum:
                minimum = c
            if c < 0 and first_negative is None:
                first_negative = (tuple(range(r)), J, D - k, k, c)
        if J == (0, 2, 4):
            print("Two-gap example: J =", J, "coefficients in ascending t-degree =", f)

    assert len(current) == comb(13, r)
    covered = sum(
        comb(i, r - 1) * comb(j, r - 1)
        for i in range(r - 1, 13)
        for j in range(r - 1, r + 12 - i)
    )
    print(r, len(current), multigap, inspected, negative, zero, minimum, covered)
    previous = current

print("First negative (I, J, a exponent, b exponent, coefficient):", first_negative)
```
