```python
from functools import cache
from fractions import Fraction
from math import comb, factorial, prod

def det(A):
    A = [row[:] for row in A]
    n = len(A)
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            p = next((i for i in range(k + 1, n) if A[i][k]), None)
            if p is None:
                return 0
            A[k], A[p] = A[p], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            x = A[i][k]
            for j in range(k + 1, n):
                A[i][j], rem = divmod(pivot * A[i][j] - x * A[k][j], prev)
                assert rem == 0
        prev = pivot
    return sign * A[-1][-1]

def hankel(seq, r, s):
    return det([seq[s+i:s+i+r] for i in range(r)])

@cache
def paired(n, z):
    middle = (n + 1) // 2 if n % 2 else 1
    return middle * prod(h*(n+1-h) + (n+1-2*h)**2*z
                         for h in range(1, n//2 + 1))

def interpolate(values):
    # Forward differences give coefficients in the falling-factorial basis.
    newton = []
    for j in range(len(values)):
        q, rem = divmod(values[0], factorial(j))
        assert rem == 0
        newton.append(q)
        values = [b-a for a, b in zip(values, values[1:])]
    g = [newton[-1]]
    for j in range(len(newton) - 2, -1, -1):
        g = [x-j*y for x, y in zip([0]+g, g+[0])]
        g[0] += newton[j]
    return g

max_share, worst = Fraction(-1), None
total_half = total_full = total_negative = total_zero = 0
print("r s S | negative_gamma | negative_C zero_C (full) | strictly_increasing_to_center")
for r in (6, 10, 14):
    for s in (1, 3, 5, 7, 9):
        S = r*(s+r-1)
        D = S//2
        ns = range(s + 2*r - 1)
        g = interpolate([hankel([paired(n, z) for n in ns], r, s)
                         for z in range(D+1)])
        assert g[0] == prod(factorial(i)*factorial(s+i) for i in range(r))
        m, q = r//2, (s-1)//2
        parity_block = [prod(range(1, 2*d, 2))**2 for d in range(q+2*m)]
        block_det = hankel(parity_block, m, q+1)
        assert block_det > 0 and g[D] == -block_det**2

        C = [0]*(D+1)
        for k in range(D, -1, -1):
            terms = [g[j]*comb(S-2*j, k-j) for j in range(k+1)]
            C[k] = sum(terms)
            pos = sum(t for t in terms if t > 0)
            share = Fraction(pos-C[k], pos)
            if share > max_share:
                max_share, worst = share, (r, s, k)
        full = C + C[-2::-1]

        # Independent check against the unpaired product (8.4) at (a,b)=(2,1).
        direct = [prod(2*h + (n+1-h) for h in range(1, n+1)) for n in ns]
        assert sum(c << k for k, c in enumerate(full)) == hankel(direct, r, s)
        neg, zero = sum(c < 0 for c in full), full.count(0)
        print(r, s, S, "|", sum(x < 0 for x in g), "|", neg, zero, "|",
              all(x < y for x, y in zip(C, C[1:])), flush=True)
        if neg:
            k = next(k for k in range(D, -1, -1) if C[k] < 0)
            print("COUNTEREXAMPLE r,s,k,S-k,C_k:", r, s, k, S-k, C[k])
        if (r, s) == (6, 1):
            print("Example gamma_top, C_center:", g[D], C[D])
        total_half += D+1
        total_full += S+1
        total_negative += neg
        total_zero += zero

print("Totals: symmetry representatives, full coefficients, negative, zero:",
      total_half, total_full, total_negative, total_zero)
print("Largest ratio |negative contributions| / positive contributions:",
      max_share, "at (r,s,k) =", worst)
```
