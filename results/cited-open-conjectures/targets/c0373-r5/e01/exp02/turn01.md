```python
from math import comb, factorial

depth = 6
bands = {}
for m in (10, 14, 18):
    r = next(i for i in range(1, m + 1) if i**3 >= m)
    for n in (m*m, m*m + m//2):
        bands[n] = (2*m - 3*r, 2*m + 3*r)

K = max(hi for lo, hi in bands.values()) + depth
D = max(bands) + K
C2, W = [], []
for q in range(D + 1):
    c = [comb(q, i) for i in range(q + 1)]
    C2.append([x*x for x in c])
    W.append([(c[i] - (c[i-1] if i else 0))**2
              for i in range(q//2 + 1)])

prev = [1] + [0]*D
cur = [1]*(D + 1)
rows = {n: [0, 1] for n in bands}
check8 = [1]
for b in range(2, K + 1):
    nxt = []
    for q in range(len(cur) - 1):
        # Pair i and q+1-i in the two products on the Toda RHS.
        rhs = sum(w * (cur[i] * cur[q+1-i]) for i, w in enumerate(W[q]))
        # Solve F_b F_{b-2} = RHS, using F_{b-2}(0) = 1.
        v = rhs - sum(C2[q][i] * (prev[i] * nxt[q-i])
                      for i in range(1, q + 1))
        nxt.append(v)
    assert nxt[:b+1] == [factorial(i) for i in range(b+1)]
    if b == 2:
        assert all(v == comb(2*q, q)//(q+1) for q, v in enumerate(nxt))
    if b <= 8:
        check8.append(nxt[8] - cur[8])
    for n in bands:
        rows[n].append(nxt[n] - cur[n])
    prev, cur = cur, nxt

assert check8 == [1, 1429, 14337, 17557, 6105, 841, 49, 1]

def shrink(a):
    return [y*y - x*z for x, y, z in zip(a, a[1:], a[2:])]

witnesses = []
print("Each depth: (positive, zero, negative); weakest relative margin "
      "as (k, floor(10^6 * L(a)[k]/a[k]^2)).")
for n, (lo, hi) in bands.items():
    left = lo - depth
    a = rows[n][left:hi+depth+1]
    assert len(a) == hi-lo+1+2*depth and min(a) > 0
    counts, margins = [], []
    for j in range(1, depth + 1):
        new = shrink(a)
        signs = [0, 0, 0]
        best = None
        for k in range(lo, hi + 1):
            t = k-left
            v, den = new[t-1], a[t]**2
            signs[0 if v > 0 else 1 if v == 0 else 2] += 1
            if den and (best is None or v*best[1] < best[0]*den):
                best = (v, den, k)
            if v < 0:
                window = rows[n][k-j:k+j+1]
                cone = window
                for _ in range(j):
                    cone = shrink(cone)
                assert cone == [v]
                witnesses.append((n, j, k, window, v))
        counts.append(tuple(signs))
        margins.append(None if best is None else
                       (best[2], 10**6*best[0]//best[1]))
        left, a = left+1, new
    print(n, (lo, hi), counts, margins)

print("Verified negative cones:", len(witnesses))
if witnesses:
    n, j, k, window, v = min(witnesses, key=lambda x: (x[0], x[1], x[2]))
    print("Witness (n,j,k):", (n,j,k))
    print("Exact original coefficients, in increasing k:", window)
    print("Apex sign, magnitude bit length:", -1, (-v).bit_length())
```
