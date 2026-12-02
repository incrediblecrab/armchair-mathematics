```python
from fractions import Fraction
from itertools import accumulate
from math import comb
from sympy import integer_nthroot

# Fixed transitions k -> k+1 only. Use k+1 colors even when the
# fence permits more; the witness has (k+1)q^k faces below q^(k+1).
K, N, scale = 32, 512, 100
v = {m: (1,) * m for m in range(1, K+3)}
low, high = {}, {}
trials = failures = 0
first_failures = []
seed1, seed2, growth1, growth2 = [], [], [], []

def floor_log_ratio(a, b):
    d = a.bit_length() - b.bit_length()
    if d >= 0:
        return d - int(a < (b << d))
    return d - int((a << -d) < b)

for n in range(1, N+1):
    w = {m: sum(row) for m, row in v.items()}
    new = {m: tuple(accumulate(row))[::-1] for m, row in v.items()}
    if n == 16:
        for m, row in v.items():
            low[m] = min(scale*y//x for x, y in zip(row, new[m]))
            high[m] = max((scale*y+x-1)//x for x, y in zip(row, new[m]))
    v = new
    if n < 6:
        continue
    r = (n-2)//2
    g = []
    for i in range(min(r, K+1)+1):
        h = sum((-1)**l * comb(n+1, l) * w[i+1-l] for l in range(i+1))
        g.append(h - sum(comb(n-2-2*j, i-j)*a for j, a in enumerate(g)))
        if i:
            # Consecutive coefficients of (1+t)^a / (1-t)^(n+1)
            # differ by a factor at most a+n+1: delete one chosen item.
            assert w[i+1] - (2*n-1)*w[i] <= g[i] <= w[i+1]
    if n < N:
        for k in range(1, len(g)-1):
            root, exact = integer_nthroot(g[k+1], k+1)
            q = int(root) + int(not exact)
            trials += 1
            if (k+1)*q**k > g[k]:
                failures += 1
                if len(first_failures) < 4:
                    first_failures.append((n, k, g[k], g[k+1], q, (k+1)*q**k))
    else:
        for k in range(1, K+1):
            # Aim: Omega_n(k+1)/2 <= gamma_k and
            # (k+1)*ceil(Omega_n(k+2)^(1/(k+1)))^k <= Omega_n(k+1)/2.
            seed1.append((w[k+1] // (2*(2*n-1)*w[k]), k))
            seed2.append((floor_log_ratio(w[k+1]**(k+1),
                ((k+1)*2**(k+1))**(k+1) * w[k+2]**k), k))
            growth1.append((Fraction(low[k+1]*(2*n-1), high[k]*(2*n+1)), k))
            growth2.append((Fraction(low[k+1]**(k+1), scale*high[k+2]**k), k))

print("finite transitions, failed sufficient witnesses, first failures:",
      trials, failures, first_failures)
print("uniform tail, minima (value, k):")
print("floor(Omega(k+1)/(2(2N-1)Omega(k))):", min(seed1))
print("whole bits in powered capacity seed:", min(seed2))
print("one-step persistence factors:", min(growth1), min(growth2))
assert min(seed1)[0] >= 1 and min(seed2)[0] >= 0
assert min(growth1)[0] >= 1 and min(growth2)[0] >= 1
```
