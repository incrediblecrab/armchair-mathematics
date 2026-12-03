```python
from collections import Counter

def gaussian(r, s, K):
    p = [1] + [0] * K
    for i in range(1, r + 1):
        for n in range(i, K + 1):
            p[n] += p[n - i]
        for n in range(K, s + i - 1, -1):
            p[n] -= p[n - s - i]
    return p

def reciprocal(r, K):
    h = [1] + [0] * K
    for i in range(2, r + 1):
        for n in range(i, K + 1):
            h[n] += h[n - i]
    return h

H = {r: reciprocal(r, 6 * (37 + 24)) for r in (3, 4)}

def slope(r, s, k):
    return H[r][k] - sum(H[r][k-s-i] for i in range(1, r+1) if k >= s+i)

def gap(m, j):
    k = 6*m - j
    return slope(4, 3*m, k) - slope(3, 4*m, k)

small = []
for m in range(2, 26):
    K = 6*m
    A, B = gaussian(4, 3*m, K), gaussian(3, 4*m, K)
    D = [a-b for a, b in zip(A, B)]
    for j in range(min(49, K)):
        k = K-j
        g = D[k] - D[k-1]
        assert g == gap(m, j)
        small.append((m, j, g))
    if m == 2:
        print("m=2, ranks 10 and 11: quartic, cubic, difference",
              A[10:12], B[10:12], D[10:12])

print("finite ranks, minimum, zero count:",
      len(small), min(g for m,j,g in small), sum(g == 0 for m,j,g in small))
print("finite zero offsets other than j=1, grouped by m:",
      {m: [j for n,j,g in small if n == m and j != 1 and g == 0]
       for m in sorted({n for n,j,g in small if j != 1 and g == 0})})
print("finite negative witnesses (m,j,gap):", [x for x in small if x[2] < 0][:5])

rays = []
bad = []
for j in range(49):
    for base in range(26, 38):
        y0, y1, y2 = (gap(base + 12*t, j) for t in range(3))
        d, e = y1-y0, y2-2*y1+y0
        def value(t):
            return y0 + d*t + e*t*(t-1)//2
        if e < 0 or (e == 0 and d < 0):
            t = 1
            while value(t) >= 0:
                t *= 2
        else:
            t = max(0, -(d//e)) if e else 0
        rays.append((j, base, y0, d, e, value(t)))
        if value(t) < 0:
            m = base + 12*t
            bad.append((m, 6*m-j, value(t)))

print("rays, negative witnesses (m,k,gap):", len(rays), bad[:5])
print("second differences:", dict(Counter(x[4] for x in rays)))
print("first differences by offset j=0,...,48:",
      [sorted({d for i,b,y,d,e,v in rays if i == j}) for j in range(49)])
print("minimum over rays:", min(x[5] for x in rays))
print("minimum over rays excluding j=1:", min(x[5] for x in rays if x[0] != 1))
print("zero-minimum rays by offset:", dict(Counter(j for j,b,y,d,e,v in rays if v == 0)))
print("identically zero rays by offset:",
      dict(Counter(j for j,b,y,d,e,v in rays if y == d == e == 0)))
```
