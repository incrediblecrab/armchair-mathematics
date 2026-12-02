```python
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb

def compare(a, b, e, d, c, D, proper=False):
    """Coefficients through D for (a,b)|(e,d) and (a,e)|(b,d)."""
    n = 1 + a + b + e + d + c
    # Pack coefficients as base-2^w digits. No retained coefficient can
    # exceed 2^(n-1) times the number of assignments of total weight <= D.
    w = (comb(n + D, D) << (n - 1)).bit_length()
    mask = (1 << (w * (D + 1))) - 1
    digit = (1 << w) - 1
    shifts = [w * i for i in range(D + 1)]

    def step(v):
        weighted = [(z << s) & mask for z, s in zip(v, shifts)]
        total = sum(weighted)
        if proper:  # Stable F: edge weight 1 - [i=j].
            return [(total - z) & mask for z in weighted]
        # Unnormalized reciprocal 2^(n-1) R: edge weight 1 + [i=j].
        return [(total + z) & mask for z in weighted]

    arm = [[1] * (D + 1)]
    for _ in range(max(a, b, e, d)):
        arm.append(step(arm[-1]))

    def join(p, r, s, t):
        right = [(u * v) & mask for u, v in zip(arm[s], arm[t])]
        for _ in range(c):
            right = step(right)
        z = sum((((u * v & mask) * y & mask) << k)
                for u, v, y, k in zip(arm[p], arm[r], right, shifts)) & mask
        return [(z >> k) & digit for k in shifts]

    return join(a, b, e, d), join(a, e, b, d)

short_long = list(combinations(range(1, 8), 2))
general = {(a, b, e, d, c)
           for (a, d), (b, e) in combinations_with_replacement(short_long, 2)
           for c in (1, 2, 5, 11)}
displayed = {(m, m, m + 1, m + 1, c)
             for m in range(1, 33) for c in (1, 2, 3, 4, 5, 8, 11, 16)}
tests = general | displayed
failures = []
for a, b, e, d, c in sorted(tests):
    n = 1 + a + b + e + d + c
    A, B = compare(a, b, e, d, c, a + b + 2)
    k = next((i for i in range(len(A)) if A[i] != B[i]), None)
    gap = None if k is None else Fraction(A[k] - B[k], 1 << (n - 1))
    expected = Fraction(3, 4)**(a + b) / 8
    if (k, gap) != (a + b + 1, expected):
        failures.append(((a, b, e, d, c), k, gap, expected))
    if a == b and d == e == a + 1 and c == 2 and a in (1, 2, 5, 16, 32):
        print("m,c,n:", (a, c, n), "first reciprocal degree:", k,
              "normalized gap:", gap)
print("general grid:", len(general), "displayed grid:", len(displayed),
      "distinct parameter tests:", len(tests), "formula failures:", len(failures))
if failures:
    print("first failures:", failures[:5])

# Independent check using proper colorings, not the reciprocal edge weights.
# Coefficients through M suffice: P = F * prod(1-q^j) has degree <= M.
for m, c in ((1, 1), (5, 2)):
    n = 4*m + c + 3
    M = comb(n, 2)
    A, B = compare(m, m, m + 1, m + 1, c, M, proper=True)
    diff = [u - v for u, v in zip(A, B)]
    low = next((k for k, v in enumerate(diff) if v), None)
    if low is not None:
        print("proper-coloring check m,c,n:", (m, c, n),
              "first stable weight and counts:", (low, A[low], B[low]))
    for j in range(1, n + 1):
        for k in range(M, j - 1, -1):
            diff[k] -= diff[k - j]
    terms = [(k, v) for k, v in enumerate(diff) if v]
    print("cleared numerator difference:",
          terms if n == 8 else {"highest term (degree, coefficient)": terms[-1]
                                if terms else None},
          "predicted highest term:", (M - 2*m - 1, 2**(c - 1) * 9**m))
```
