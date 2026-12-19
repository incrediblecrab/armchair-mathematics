```python
from math import comb, factorial, isqrt
from fractions import Fraction

lo, hi = 4096, 65536
# Counts: R_a > 1/2, integral forced b^2, admissible even square, moment hit.
counts = {"weights": [0]*4, "jumps": [0]*4}
hits = []
for m in range(lo, hi + 1):
    U = V = 1
    for a in range(1, m):
        U *= m - a + 1
        V *= m + a
        D = 2*U - V
        if D <= 0:
            break
        branch = "weights" if a % 2 else "jumps"
        n = 2*m + (branch == "jumps")
        if n <= 8192:
            continue
        c = counts[branch]
        c[0] += 1
        s, rem = divmod(2*a*a*U, D)
        if rem:
            continue
        c[1] += 1
        b = isqrt(s)
        if b*b != s or b % 2 or not a < b <= m:
            continue
        c[2] += 1
        A, B = comb(2*m, m+a), comb(2*m, m+b)
        if b*b*B != a*a*A:
            continue
        c[3] += 1
        C = comb(2*m, m)
        moments = [Fraction(sum(w*x**j for x, w in
                   [(-b,B), (-a,-A), (0,C), (a,-A), (b,B)]), C)
                   for j in range(5)]
        assert moments == [0, 0, 0, 0, a*a*b*b]
        hits.append((branch, n, m, a, b, moments))
print("m range:", (lo, hi), "counts:", counts, "hits:", hits)

# Check the finite inequalities for an exclusion extending beyond the scan.
# In lowest terms R_a has denominator >= (m+1)^a/(2a-1)!,
# whereas a hit would give R_a = b^2/[2(b^2-a^2)], of denominator < 2m^2.
print("R_2(4096):", Fraction(lo*(lo-1), (lo+1)*(lo+2)))
print("exceptions to 4096^(a-2) > 2(2a-1)! for 3 <= a < 32:",
      [a for a in range(3, 32) if lo**(a-2) <= 2*factorial(2*a-1)])
print("floor of 32^60 / [2(63)!]:", 32**60 // (2*factorial(63)))
```
