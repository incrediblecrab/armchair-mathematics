```python
from itertools import combinations
from math import comb, factorial, prod

def moment(n):
    p = [1]
    for h in range(1, n + 1):
        q = [0] * (len(p) + 1)
        for k, v in enumerate(p):
            q[k] += h * v
            q[k + 1] += (n + 1 - h) * v
        p = q
    return p

c = [moment(n) for n in range(21)]
prev = {(j,): c[j] for j in range(17)}
total = 0

for r in range(2, 6):
    I = tuple(range(r))
    curr = {}
    gapped = checked = zeros = negatives = 0
    first_negative = min_mixed = None

    for J in combinations(range(17), r):
        S = sum(I) + sum(J)
        d = [0] * (S + 1)
        for u, j in enumerate(J):
            sub = prev[J[:u] + J[u + 1:]]
            sign = (-1) ** (r - 1 + u)
            for k, v in enumerate(c[r - 1 + j]):
                w = sign * v
                for m, z in enumerate(sub):
                    d[k + m] += w * z
        curr[J] = d

        # At t=0, factoring j! from each column leaves a monic Vandermonde.
        assert d[0] == prod(factorial(j) for j in J) * prod(y - x for x, y in combinations(J, 2))
        assert d == d[::-1]
        gapped += J[-1] - J[0] != r - 1
        for k in range(S // 2 + 1):
            v = d[k]
            checked += 1
            zeros += v == 0
            negatives += v < 0
            if v < 0 and first_negative is None:
                first_negative = (I, J, S - k, k, v)
            if k and (min_mixed is None or v < min_mixed[0]):
                min_mixed = (v, J, k)

    assert len(curr) == comb(17, r)
    total += len(curr)
    print(f"r={r} minors={len(curr)} gapped={gapped} half_coefficients={checked} "
          f"zeros={zeros} negatives={negatives} min_mixed=(value,J,k):{min_mixed}")
    if first_negative is not None:
        print("Witness (I,J,a_exponent,b_exponent,coefficient):", first_negative)
    if r == 2:
        print("I=(0,1), J=(0,2), ascending coefficients:", curr[(0, 2)])
    prev = curr

assert total == 9384
print("Total minors:", total)
```
