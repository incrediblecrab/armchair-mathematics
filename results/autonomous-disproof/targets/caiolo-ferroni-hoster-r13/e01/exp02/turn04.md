```python
from itertools import accumulate
from math import factorial
from time import monotonic

N = 600
start = monotonic()
C = [[1]]
for i in range(1, N + 1):
    a = C[-1]
    C.append([1] + [u+v for u, v in zip(a, a[1:])] + [1])

def rows():
    c, R = [0, 1], [None, [1]]
    for n in range(2, N + 1):
        c = [0] + [(n-1)*c[k] + c[k-1] for k in range(1, n)] + [1]
        d, mid = n-2, (n-1)//2
        diff, h = [0]*n, [0]*(mid+1)
        for k in range(1, n):
            gap, ck = n-k, c[k]
            for j, v in enumerate(R[k][:mid+1]):
                w = ck*v
                h[j] += w
                if gap > 1:
                    diff[j+1] += w
                    diff[j+gap] -= w
        half = list(accumulate(diff[:mid+1]))
        # J_gap is symmetric about gap/2, so R_n is symmetric about (n-1)/2.
        R.append(half + (half[-2::-1] if n % 2 else half[::-1]))
        assert len(R[n]) == n
        if n < 257 and n not in (8, 9, 256):
            continue
        m = d//2
        g = []
        for i in range(m+1):
            g.append(h[i] + half[i] - sum(g[k]*C[d-2*k][i-k] for k in range(i)))
        assert min(g) > 0 and g[0] == factorial(n-1)
        yield n, g

def sturm_positive(g, p):
    S = 1 << p
    def normalize(lo, hi):
        j = hi[0].bit_length()
        num, bias = S << j, (1 << j)-1
        L, U = num//hi[0], (num+lo[0]-1)//lo[0]
        return ([S]+[(a*L) >> j for a in lo[1:]],
                [S]+[(b*U+bias) >> j for b in hi[1:]])
    a = g[::-1]
    d = len(a)-1
    b = [(d-i)*v for i, v in enumerate(a[:-1])]
    al, au = normalize(a, a)
    bl, bu = normalize(b, b)
    while len(bl) > 1:
        sl, su = al[1]-bu[1], au[1]-bl[1]
        if sl < 0:
            return False
        lo, hi = [], []
        for i in range(2, len(al)):
            l = ((sl*bl[i-1]) >> p) - au[i]
            u = ((su*bu[i-1]+S-1) >> p) - al[i]
            if i < len(bl):
                l += bl[i]
                u += bu[i]
            if l <= 0:
                return False
            lo.append(l)
            hi.append(u)
        al, au = bl, bu
        bl, bu = normalize(lo, hi)
    return True

last = None
for n, g in rows():
    if n == 8:
        assert g == [5040, 147518, 416724, 85680]
    if n == 9:
        assert g == [40320, 2055688, 10985234, 7418160]
    p0 = max(8*n+128, g[-1].bit_length()-g[0].bit_length()+2*n+64)
    if not any(sturm_positive(g, p) for p in (p0, 2*p0, 4*p0)):
        print("Inconclusive enclosure at n =", n, flush=True)
        break
    last = n
    m = (n-2)//2
    if n in (8, 9, 256, 257) or n % 32 == 0:
        print("n, deg G, deg Q, V(-inf), V(0):", n, m, m, m, 0,
              "seconds:", round(monotonic()-start, 1), flush=True)
    if monotonic()-start > 215:
        break
if last is not None and last >= 257:
    print("Every integer n from 257 to", last, "inclusive certified:",
          "deg G = deg Q = V(-inf) = (n-2)//2, V(0) = 0.", flush=True)
```
