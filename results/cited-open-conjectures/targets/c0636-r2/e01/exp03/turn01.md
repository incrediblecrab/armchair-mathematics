```python
from math import isqrt
from operator import sub

def experiment(n):
    m = 5*n
    w, a, b = 5*m, 2*m-1, 3*m-1
    T = (5*m*m-5*m+4)//2
    v12 = 5*m*m*(6*m+1)  # 12 sigma^2
    h = [1] + [0]*T

    # After step j, h agrees through T with [w+j choose j]_q.
    for j in range(1, m+1):
        end = min(T, w*j) + 1
        s = w+j
        if s < end:
            h[s:end] = map(sub, h[s:end], h[:end-s])
        for t in range(j, end):
            h[t] += h[t-j]

    for s in (a, b):
        for t in range(s, T+1):
            h[t] += h[t-s]

    def gap(t):
        return h[t] + h[t-2] - 2*h[t-1]

    # Scan every integer offset through three standard deviations.
    lo = max(2, T-isqrt(9*v12//12))
    best = T
    num, den = gap(T), 2*h[T-1]
    neg = zero = 0
    first = None
    for t in range(lo, T+1):
        p, d = gap(t), 2*h[t-1]
        if p < 0:
            neg += 1
            if first is None:
                first = (t, h[t], h[t-1], h[t-2], p)
        zero += (p == 0)
        if p*den < num*d:
            best, num, den = t, p, d

    print("n,m,lo,T,tested,negative,zero,min_relative_at:",
          n, m, lo, T, T-lo+1, neg, zero, best)
    print("x, t, floor(10^6 * 5m^3 * gap/(2H[t-1])):")
    for twice_x in (0, 1, 2, 4, 6):
        t = T-isqrt(twice_x**2*v12//48)
        print((twice_x, 2), t, 10**6*5*m**3*gap(t)//(2*h[t-1]))
    print("exact central gap:", gap(T), flush=True)
    if first is not None:
        print("counterexample (t,H[t],H[t-1],H[t-2],gap):", first, flush=True)
    return neg

for n in (12, 61, 80):
    if experiment(n):
        break
```
