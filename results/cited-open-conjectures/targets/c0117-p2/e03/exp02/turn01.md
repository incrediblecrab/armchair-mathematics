```python
from math import comb, factorial, prod
from fractions import Fraction
from collections import Counter

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    return out

# Kauers-Wang (2), solved for P_{s,s-j}, only at s >= 2j.
J, N = 64, 256
P = [[0] * (J + 1) for _ in range(N + 1)]
for s in range(N + 1):
    P[s][0] = 1
    for j in range(1, min(J, s // 2) + 1):
        prev = P[s-1][j-1] + (P[s-1][j-2] if j >= 2 else 0)
        q, rem = divmod(s*s*prev - (2*s-j)*P[s][j-1], j)
        assert rem == 0 and q > 0
        P[s][j] = q

# Interpolate at 2j,...,4j; evaluate down to 2j-2, including
# negative Newton arguments via the generalized binomial recurrence.
A = {}
for j in range(J + 1):
    c = newton([P[s][j] for s in range(2*j, 4*j + 1)])
    for s in range(max(0, 2*j-2), N + 1):
        b, v = 1, 0
        for h, ch in enumerate(c):
            v += ch*b
            b = b*(s-2*j-h)//(h+1)
        A[s, j] = v
        assert s < 2*j or v == P[s][j]

# Independent RSK/hook-length check of every factor at the first ray's origin.
def parts(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for tail in parts(n-k, k):
            yield (k,) + tail

def hook_count(s, j):
    total = 0
    for tail in parts(j, s-j):
        shape = (s-j,) + tail
        hooks = prod(width-col + sum(w >= col for w in shape[i+1:]) + 1
                     for i, width in enumerate(shape)
                     for col in range(1, width+1))
        f, rem = divmod(factorial(s), hooks)
        assert rem == 0
        total += f*f
    return total

for s in (32, 33, 34):
    for j in range(18):
        correction = (comb(32, 16)//17)**2 if (s, j) == (32, 17) else 0
        assert hook_count(s, j) == A[s, j] - correction

signs = Counter()
exceptions = []
origins = []
min_c = None
for r in range(17, 65):
    m = 2*r - 1
    cat2 = (comb(2*r-2, r-1)//r)**2
    vals = []
    for n in range(m, m+2*r+1):
        L = sum(A[m-1, i]*A[n+1, r-i] for i in range(r+1)) - cat2
        R = sum(A[m, i]*A[n, r-i] for i in range(r+1))
        vals.append(L-R)
        if n == m:
            origins.append((r, L, R, L-R, cat2))
        if L < R:
            print("COUNTEREXAMPLE (r,m,n,d,L,R,D)", r, m, n, m+n-r, L, R, L-R)
    c = newton(vals)
    assert c[2*r] == 0 and c[2*r-1] == factorial(2*r)//factorial(r)
    for k, v in enumerate(c):
        signs[(v > 0) - (v < 0)] += 1
        if k < 2*r:
            min_c = min(min_c, (v, r, k)) if min_c is not None else (v, r, k)
            if v <= 0:
                exceptions.append((r, k, v))

print("rays; Newton signs; nonpositive below degree cap:",
      len(origins), dict(signs), len(exceptions), exceptions[:5])
print("minimum n=m difference (r,L,R,D,Cat^2):", min(origins, key=lambda row: row[3]))
print("minimum nonterminal Newton coefficient (value,r,k):", min_c)
print("origin differences strictly increasing in r:",
      all(a[3] < b[3] for a, b in zip(origins, origins[1:])))
r, L, R, D, C = max(origins, key=lambda row: Fraction(row[4], row[3]+row[4]))
print("largest origin correction / uncorrected difference (r,exact fraction):",
      r, Fraction(C, D+C))
```
