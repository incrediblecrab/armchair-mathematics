```python
from math import comb, factorial, prod
from tempfile import NamedTemporaryFile
from time import monotonic

start = monotonic()
N = 301
fac = [factorial(t) for t in range(N + 1)]
# U[k][t] counts permutations of size t with LIS at most k.
U = [[1] + [0] * N for _ in range(N + 2)]
for t in range(1, N + 1):
    b = [comb(t - 1, i) for i in range(t)]
    w = [v*v for v in b]
    v = [(i, (b[i] - b[i-1])**2) for i in range(1, (t+1)//2)]
    # For F_k(z) = sum_t U[k][t] z^t/(t!)^2, the Toda identity
    # F_k (z F_k')' - z (F_k')^2 = F_{k-1} F_{k+1}
    # gives this integer recurrence by extracting degree t-1.
    for k in range(1, t):
        lo, mid, hi = U[k-1:k+2]
        mid[t] = (sum(w[i] * lo[i] * hi[t-1-i] for i in range(t))
                  - sum(c * mid[i] * mid[t-i] for i, c in v))
    for k in range(t, N + 2):
        U[k][t] = fac[t]

P = [[1]] + [[0] + [U[k][t] - U[k-1][t] for k in range(1, t+1)]
             for t in range(1, N+1)]
for t in range(1, N+1):
    assert sum(P[t]) == fac[t] and min(P[t][1:]) > 0
    assert P[t][1] == P[t][-1] == 1
    if t >= 2:
        assert P[t][-2] == (t-1)**2
        assert P[t][2] + 1 == comb(2*t, t)//(t+1)

def partitions(t, cap):
    if not t:
        yield ()
    for h in range(min(t, cap), 0, -1):
        for tail in partitions(t-h, h):
            yield (h,) + tail

for t in range(1, 19):
    check = [0] * (t+1)
    for shape in partitions(t, t):
        cols = [sum(h > j for h in shape) for j in range(shape[0])]
        hooks = prod(h-j + cols[j]-i-1
                     for i, h in enumerate(shape) for j in range(h))
        f, rem = divmod(fac[t], hooks)
        assert rem == 0
        check[shape[0]] += f*f
    assert check == P[t]

with NamedTemporaryFile(mode="w", dir=".", prefix="chen13-lis-301-", suffix=".hex",
                        delete=False, encoding="ascii") as out:
    for row in P:
        print(" ".join(format(v, "x") for v in row), file=out)
    print("Exact rows saved:", out.name)
print("Reconstructed through", N, "hook-length agreement through 18; seconds:",
      round(monotonic()-start, 2))

def coeff(a, b, d):
    return sum(P[a][i] * P[b][d-i]
               for i in range(max(1, d-b), min(a, d-1)+1))

diffs = [coeff(m-1, 46, d)-coeff(m, 45, d)
         for m in range(2, 37) for d in range(3, m+45)]
print("n=45 direct convolution: positive, zero, negative, minimum:",
      sum(x > 0 for x in diffs), diffs.count(0), sum(x < 0 for x in diffs), min(diffs))
```
