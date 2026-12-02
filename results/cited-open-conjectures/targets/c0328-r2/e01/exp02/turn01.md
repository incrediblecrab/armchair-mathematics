```python
def gaussian(r, w, limit):
    # Expand the paper's product exactly modulo q^(limit+1).
    g = [1] + [0] * limit
    for i in range(1, r + 1):
        for j in range(i, limit + 1):
            g[j] += g[j - i]
        for j in range(limit, w + i - 1, -1):
            g[j] -= g[j - w - i]
    return g

def P(n):
    return (n*n + 6*n + 12) // 12 if n >= 0 else 0

def R(n):
    return n // 6 + int(n % 6 != 1) if n >= 0 else 0

checked = zeros = 0
minimum = None
previous = {}
for t in range(2, 513):
    mid = 6*t
    A, B = gaussian(4, 3*t, mid), gaussian(3, 4*t, mid)
    h4 = [A[0]] + [x-y for x, y in zip(A[1:], A)]
    h3 = [B[0]] + [x-y for x, y in zip(B[1:], B)]
    for j in range(1, mid + 1):
        s, e = mid-j, j % 2
        gap = h4[j] - h3[j]
        if gap < 0:
            print("COUNTEREXAMPLE (a,b,c,d), j, D[j-1], D[j]:",
                  (3, 4, 3*t, 4*t), j, A[j-1]-B[j-1], A[j]-B[j])
            raise SystemExit
        checked += 1
        zeros += (gap == 0)
        minimum = gap if minimum is None else min(minimum, gap)
        assert h4[j] == P((j-3*e)//2) - P(j-3*t-1)
        assert h3[j] == R(j) - max(0, (j-4*t+1)//2)
        if s <= 2*t:
            assert h3[j] == int(e == 0) + s//3
        if t >= 4 and s <= 2*(t-2):
            # Compare at the same offset s from the two midpoints.
            assert h4[j] - previous[t % 2][j-12] == (s+2-3*e)//2
    assert (h4[mid-1], h3[mid-1]) == (0, 0)
    assert (h4[mid], h3[mid]) == (t//2+1, 1)
    if t in (2, 3, 511, 512):
        print("t =", t, "; (H4,H3) at offsets s=0,1,2,3:",
              [(h4[mid-s], h3[mid-s]) for s in range(4)])
    previous[t % 2] = h4

print("t=2..512; ranks checked:", checked, "; minimum slope gap:", minimum,
      "; ranks attaining it:", zeros)
```
