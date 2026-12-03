```python
from itertools import combinations as C, combinations_with_replacement as CR, product
from math import comb
from collections import Counter

def hilbert(a, b):
    t = len(a)
    shifts = Counter({0: 1})
    for j in range(1, 5):
        for cols in C(b, t+j-1):
            for rows in CR(a, j-1):
                shifts[sum(a)+sum(cols)+sum(rows)] += (-1)**j
    def h(k):
        return sum(c*comb(4+k-e, 4) for e, c in shifts.items() if e <= k)
    n = h(max(shifts))
    assert n == h(max(shifts)+1)
    return n, h, sorted((e, c) for e, c in shifts.items() if c)

for d in (3, 4):
    omega = sorted((w for w in product(range(d+1), repeat=5)
                    if sum(w) == d and d not in w[1:4]), reverse=True)
    by_deficiency = []
    raw_hits = []
    for t in (2, 3):
        for a in CR((0, 1), t):
            for b in CR((1, 2, 3), t+3):
                n, h, P = hilbert(a, b)
                k = 3*d-5
                g = n-h(k)
                r = 4+g
                if n >= d**4 or not 4 <= r <= comb(4+d,4):
                    continue
                w = omega[r-4]
                H = sum(w[i]*d**(3-i) for i in range(4))
                gap = d**4-n-H
                by_deficiency.append((n, g, gap, t, a, b))
                if gap > 0:
                    low = [J for J in C(range(1,t+4),t)
                           if sum(a)+sum(b[i-1] for i in J) <= d]
                    raw_hits.append((t,a,b,n,h(k),g,r,w,H,d**4-n,gap,P,low))
    print("d =",d,"raw strict hits (t,a,b,n,h,g,r,omega,H,residual,gap,P,low minors):")
    print(raw_hits)
    if d == 3:
        small = [v for v in by_deficiency if v[0] <= 35]
        gmax = max(v[1] for v in small)
        print("n<=35: profile count, maximum deficiency, maximizers:",
              len(small), gmax, [v for v in small if v[1]==gmax])
    else:
        positive_g = [v for v in by_deficiency if v[1] > 0]
        closest = max(v[2] for v in positive_g)
        print("positive deficiency before height checks: count, maximum gap, maximizers:",
              len(positive_g), closest, [v for v in positive_g if v[2]==closest])
```
