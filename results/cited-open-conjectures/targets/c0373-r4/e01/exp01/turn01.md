```python
from math import comb, factorial, gcd
from functools import reduce
import sys
sys.set_int_max_str_digits(0)

def in_shoulder(n, k):
    # (k-2*sqrt(n))^6 <= 4096*n, compared in Z[sqrt(n)].
    u, v = k*k + 4*n, 4*k
    a = u**3 + 3*u*v*v*n - 4096*n
    b = 3*u*u*v + v**3*n
    return a <= 0 or a*a <= n*b*b

windows = {n: [k for k in range(1, n+1) if in_shoulder(n, k)]
           for n in range(64, 257)}
K = max(ks[-1]+6 for ks in windows.values())
assert K <= 48 and min(ks[0]-6 for ks in windows.values()) >= 1

D = 304
W, S = [], []
for m in range(D):
    c = [comb(m, h) for h in range(m+1)]
    S.append([x*x for x in c])
    W.append([x*(x-y) for x, y in zip(c, [0]+c)])

# F[j][m] = (m!)^2 [z^m] F_j. W is the combined convolution
# for F_j (z F_j')' - z (F_j')^2; S is ordinary multiplication.
F = [[1]+[0]*D, [1]*(D+1)]
for j in range(1, K):
    b, a = F[-2:]
    v = []
    for m in range(len(a)-1):
        numerator = sum(w*a[h]*a[m+1-h] for h, w in enumerate(W[m]))
        v.append(numerator - sum(S[m][h]*b[h]*v[m-h] for h in range(1, m+1)))
    F.append(v)
    assert all(v[m] == factorial(m) for m in range(j+2))
    assert v[j+2] == factorial(j+2)-1
assert all(x == comb(2*m, m)//(m+1) for m, x in enumerate(F[2]))
assert [F[k][9]-F[k-1][9] for k in range(1, 10)] == [
    1, 4861, 89497, 167449, 83029, 16465, 1513, 64, 1]

stats = {r: [0, 0, 0] for r in range(2, 7)}  # negative, zero, positive
margins, snapshots, witness = {}, {}, None
for n, ks in windows.items():
    left, right = ks[0]-6, ks[-1]+6
    base = [F[k][n]-F[k-1][n] for k in range(left, right+1)]
    assert min(base) > 0
    row = base
    for r in range(1, 7):
        squares = [x*x for x in row[1:-1]]
        row = [s-p*q for s, p, q in zip(squares, row, row[2:])]
        if r == 1:
            continue
        for k in ks:
            i = k-left-r
            value = row[i]
            if r == 2:
                p, q, c, d, e = base[k-left-2:k-left+3]
                assert value == c*(c**3-2*q*c*d+q*q*e+p*d*d-p*c*e)
            stats[r][1+(value > 0)-(value < 0)] += 1
            if squares[i]:
                margin = (10**6*value//squares[i], n, k)
                margins[r] = min(margins.get(r, margin), margin)
                if n in (64, 128, 192, 256):
                    snapshots[n, r] = min(snapshots.get((n, r), margin), margin)
            if value < 0:
                counts = base[k-left-r:k-left+r+1]
                g = reduce(gcd, counts)
                reduced, rem = divmod(value, g**(2**r))
                assert rem == 0
                key = (abs(reduced).bit_length(), n, r, k)
                if witness is None or key < witness[0]:
                    witness = (key, counts, g, reduced)

print("rows, shoulder centers, largest series index:", len(windows),
      sum(map(len, windows.values())), K)
for r in stats:
    print("order", r, "negative/zero/positive", stats[r],
          "min floor(10^6 * L^r/(L^(r-1))^2), n, k:", margins[r])
for n in (64, 128, 192, 256):
    print("n", n, "k range", (windows[n][0], windows[n][-1]),
          "minimum margins in millionths by order:",
          [snapshots[n, r][0] for r in stats])
if witness is not None:
    (_, n, r, k), counts, g, reduced = witness
    print("certificate (n,k,r):", (n, k, r))
    print("starting counts in increasing k:", counts)
    print("exact negative integer = reduced * gcd^(2^r); gcd =", g)
    print("reduced =", reduced)
```
