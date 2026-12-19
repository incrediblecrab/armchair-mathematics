```python
from math import isqrt

def scan(n):
    m = 5*n
    w = 5*m
    T = (w*m - 5*m + 4)//2
    # All integer degrees on the left half with x <= 2.
    floor_4sigma = isqrt(20*m*m*(6*m+1)//3)
    L = (w*m - floor_4sigma + 1)//2

    g = [1]*(w//2 + 1)
    for j in range(2, m+1):
        cap = min(T, w*j//2)
        old_degree = w*(j-1)
        g.extend([g[old_degree-s] for s in range(len(g), cap+1)])
        for s in range(cap, w+j-1, -1):
            g[s] -= g[s-w-j]
        for s in range(j, cap+1):
            g[s] += g[s-j]

    def delta(s):
        return 0 if s < 0 else g[s] - (g[s-1] if s else 0)

    def endpoint_sum(t):
        result = u = 0
        while m*u - u//2 <= t:
            result += delta(t-m*u+u//2) - delta(t-m*u+(u+2)//3-1)
            u += 1
        return result

    probes = {t: endpoint_sum(t) for t in (L, (L+T)//2, T)}
    for s in range(T, 1, -1):
        g[s] += g[s-2] - 2*g[s-1]
    g[1] -= 2*g[0]
    raw_min_at = min(range(L, T+1), key=g.__getitem__)
    raw_negative_count = sum(g[t] < 0 for t in range(L, T+1))

    # Apply both geometric denominators separately to the positive and
    # absolute negative parts of the raw second differences.
    pos = g
    neg = [0]*(T+1)
    for s, d in enumerate(pos):
        if d < 0:
            pos[s], neg[s] = 0, -d
    for shift in (2*m-1, 3*m-1):
        for s in range(shift, T+1):
            pos[s] += pos[s-shift]
            neg[s] += neg[s-shift]
    assert all(pos[t]-neg[t] == v for t, v in probes.items())

    peak = L
    nonpositive = ties = 0
    for t in range(L, T+1):
        if pos[t] <= neg[t]:
            if nonpositive == 0:
                print("first nonpositive n,t,pos,neg,coefficient:",
                      n, t, pos[t], neg[t], pos[t]-neg[t], flush=True)
            nonpositive += 1
        assert pos[t] > 0
        cmp = neg[t]*pos[peak] - neg[peak]*pos[t]
        if cmp > 0:
            peak, ties = t, 1
        elif cmp == 0:
            ties += 1
    print("n,L,T,degree_count,raw_negative_count,raw_min_at,"
          "nonpositive_count,ratio_max_at,max_ties,floor(1e9*max_ratio):",
          n, L, T, T-L+1, raw_negative_count, raw_min_at,
          nonpositive, peak, ties, 10**9*neg[peak]//pos[peak], flush=True)

for n in (4, 61, 62, 63, 64, 65, 80, 100):
    scan(n)
```
