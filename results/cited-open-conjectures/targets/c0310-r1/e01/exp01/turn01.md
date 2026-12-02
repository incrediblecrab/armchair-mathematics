```python
from functools import cache
from itertools import combinations
from math import factorial, prod

BUDGET = 20

@cache
def moment(n):
    p = [1]
    for h in range(1, n + 1):
        q = [0] * (len(p) + 1)
        for k, v in enumerate(p):
            q[k] += (n + 1 - h) * v
            q[k + 1] += h * v
        p = q
    return tuple(p)

@cache
def minor(J):
    if not J:
        return (1,)
    i = len(J) - 1
    S = i * (i + 1) // 2 + sum(J)
    out = [0] * (S + 1)
    for col, j in enumerate(J):
        cofactor = minor(J[:col] + J[col + 1:])
        sign = (-1) ** (i + col)
        for u, x in enumerate(moment(i + j)):
            sx = sign * x
            for v, y in enumerate(cofactor):
                out[u + v] += sx * y
    return tuple(out)

first_negative = None
for r in range(2, 6):
    I = tuple(range(r))
    counts = [0] * (BUDGET + 1)
    inspected = zeros = negatives = 0
    smallest = None
    for J in combinations(range(r + BUDGET), r):
        gap = sum(J) - sum(I)
        if gap > BUDGET:
            continue
        counts[gap] += 1
        S = sum(I) + sum(J)
        p = minor(J)
        edge = prod(factorial(j) for j in J) * prod(y - x for x, y in combinations(J, 2))
        assert len(p) == S + 1 and p[0] == edge and p == p[::-1], (I, J)
        for k in range(S // 2 + 1):
            v = p[k]
            inspected += 1
            zeros += (v == 0)
            negatives += (v < 0)
            if smallest is None or v < smallest[0]:
                smallest = (v, J, k)
            if v < 0 and first_negative is None:
                first_negative = (I, J, S, k, v)

    # Independent partition count, using conjugation to bound the largest part by r.
    expected = [1] + [0] * BUDGET
    for part in range(1, r + 1):
        for g in range(part, BUDGET + 1):
            expected[g] += expected[g - part]
    assert counts == expected
    covered = sum(x * y for g, x in enumerate(counts) for y in counts[:BUDGET + 1 - g])
    print(f"rank={r} contiguous_row_minors={sum(counts)} "
          f"ordered_I_J_covered_by_LR={covered} half_coefficients={inspected} "
          f"zeros={zeros} negatives={negatives} minimum_(value,J,k)={smallest}")

print("gapped checksum I=(0,1), J=(0,2), coefficients ascending:", minor((0, 2)))
print("first negative (I,J,S,k,[a^k b^(S-k)]):", first_negative)
```
