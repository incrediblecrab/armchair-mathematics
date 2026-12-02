```python
from fractions import Fraction
from math import comb, gcd
from time import monotonic
import sys

sys.set_int_max_str_digits(0)
start = monotonic()
N, dense, Q = 16384, 2048, 10**9
targets = set(range(dense + 1)) | {4096, 8192, 16384}
H = Fraction(0)
degree = [0]
for s in range(1, N + 1):
    H += Fraction(1, s)
    k = (3 * H.numerator) // H.denominator
    if k != degree[-1]:
        targets.update((s - 1, s))
    degree.append(k)

need = {}
for s in targets:
    for n in range(s, s + 6):
        need[n] = max(need.get(n, 0), degree[s])

# c_n(t) = (1-t)^n F_n((n+1)t/(1-t)), F_n(z) = product_{j=1}^n (j+z).
# Maintain the truncated integer coefficients of F_n with a common factor removed.
K = degree[-1]
u, scale = [1] + [0] * K, 1
rows = {}
def term(w, x, y, z, v, k):
    return sum(w[k-j] * sum(x[i]*y[j-i] - z[i]*v[j-i] for i in range(j+1))
               for j in range(k+1))

counts = [0, 0, 0]
positive = completed_dense = 0
large_lo = large_hi = None
checkpoints = {8, 256, 512, 1024, 2048, 4096, 8192, 16384}
for n in range(N + 6):
    if n % 32 == 0 and monotonic() - start > 255:
        print("Time cutoff before n =", n, flush=True)
        break
    if n:
        for i in range(min(n, K), 0, -1):
            u[i] = n*u[i] + u[i-1]
        u[0] *= n
        if n % 64 == 0:
            g = gcd(*u)
            scale *= g
            u = [x//g for x in u]
    if n in need:
        k = need[n]
        v = [u[i]*(n+1)**i for i in range(min(k, n)+1)]
        row = [sum((-1 if (j-i) % 2 else 1)*comb(n-i, j-i)*v[i]
                   for i in range(min(j, n)+1)) for j in range(k+1)]
        rows[n] = scale, row
    rows.pop(n-6, None)
    s = n-5
    if s not in targets:
        continue
    k = degree[s]
    base = rows[s][0]
    polys = []
    for m in range(s, s+6):
        g, row = rows[m]
        factor, rem = divmod(g, base) if g != base else (1, 0)
        assert not rem
        polys.append(row if factor == 1 else [factor*x for x in row])
    a, b, c, d, e, f = polys
    A = term(f, a, c, b, b, k)
    B = term(d, a, e, b, d, k)
    C = term(c, b, e, c, d, k)
    residual = A+C-B
    D = base**3 * residual
    assert min(A, B, C) > 0
    E = (s+2)*(s+3)
    B0 = d[0]*(a[0]*e[0] - b[0]*d[0])
    D0 = f[0]*(a[0]*c[0]-b[0]**2) + c[0]*(b[0]*e[0]-c[0]*d[0]) - B0
    assert E*D0 == 2*B0
    num, den = E*residual, 2*B
    counts[1 + (num > den) - (num < den)] += 1
    positive += D > 0
    completed_dense += s <= dense
    excess = Q*s*(num-den)//den
    if s >= 512:
        point = (excess, s, k)
        large_lo = point if large_lo is None else min(large_lo, point)
        large_hi = point if large_hi is None else max(large_hi, point)
    if s in checkpoints:
        print("s,k,bits(D),floor(1e9*ratio_to_edge),floor(1e9*s*(ratio_to_edge-1)):",
              s, k, D.bit_length(), Q*num//den, excess, flush=True)
    if s == 8 or D <= 0:
        print("exact s,k,A,B,C,D:", s, k, base**3*A, base**3*B, base**3*C, D, flush=True)
    if D < 0:
        break
print("tested/planned, dense prefix count, strictly positive, below/equal/above edge:",
      sum(counts), len(targets), completed_dense, positive, counts)
print("scaled excess floor extrema for tested s>=512 (floor, s, k):", large_lo, large_hi)
```
