```python
from itertools import accumulate, islice
from operator import sub
from time import monotonic

def divide(v, k):
    for r in range(min(k, len(v))):
        v[r::k] = accumulate(v[r::k])

def multiply(v, k):
    if k < len(v):
        v[k:] = map(sub, v[k:], v)

def initial_box(m):
    mid = 5*m*m // 2
    g = [1]
    for j in range(1, m+1):
        g.extend([0] * (min(mid, 5*m*j) + 1 - len(g)))
        multiply(g, 5*m+j)
        divide(g, j)
    return g

def next_box(g, m):
    # Reflect the old Gaussian coefficients to the new truncation degree.
    deg = 5*m*m
    mid = 5*(m+5)**2 // 2
    g.extend(reversed(g[deg-mid : deg-(len(g)-1)]))
    assert len(g) == mid+1
    for j in range(1, 6):
        multiply(g, 6*m+j)
        divide(g, m+j)
    for j in range(1, 26):
        multiply(g, 6*m+5+j)
        divide(g, 5*m+j)

def product_oracle(m, t):
    z = [1] + [0]*t
    for k in (*range(2, m+1), 2*m-1, 3*m-1):
        divide(z, k)
    for k in (1, *range(5*m+1, 6*m+1)):
        multiply(z, k)
    return z[t]

def scan(n, g):
    m = 5*n
    L, T = 25*m+15, (5*m*m-5*m+4)//2
    d = [g[0], *map(sub, islice(g, 1, T+1), g)]
    p = [d[0], *map(sub, islice(d, 1, None), d)]

    # X_h is a window sum of the raw second differences. Only windows
    # intersecting an actual negative entry can contribute to B.
    runs = []
    for s, x in enumerate(p):
        if x < 0:
            if runs and runs[-1][1] == s-1:
                runs[-1][1] = s
            else:
                runs.append([s, s])
    neg = [0]*(T-L+1)
    h = 0
    while (lo := m*h-h//2) <= T:
        w = h//2 - (h+2)//3 + 1
        if w:
            last = L-lo-1
            for i, j in runs:
                if i > T-lo:
                    break
                start = max(i, last+1)
                end = min(j+w-1, T-lo)
                for s in range(start, end+1):
                    x = d[s] - (d[s-w] if s >= w else 0)
                    if x < 0:
                        neg[lo+s-L] -= x
                last = max(last, end)
        h += 1

    # Convolving the raw second differences with the two geometric series
    # gives P=A-B; hence A=P+B without a second pass over positive windows.
    divide(p, 2*m-1)
    divide(p, 3*m-1)
    best_t = None
    best_b, best_a = 0, 1
    prev_b, prev_a = 0, 0
    ties = drops = zero_a = positive_b = 0
    first_b = None
    min_p = p[L]
    min_t = L
    for t, b in enumerate(neg, L):
        a = p[t]+b
        assert a >= 0
        if b > a:
            cert = product_oracle(m, t)
            assert cert == a-b < 0
            print("COUNTEREXAMPLE (n,t,B,A,oracle):", n,t,b,a,cert, flush=True)
            return False
        if p[t] < min_p:
            min_p, min_t = p[t], t
        if b:
            positive_b += 1
            if first_b is None:
                first_b = t
        if a:
            delta = b*best_a-best_b*a
            if best_t is None or delta > 0:
                best_t, best_b, best_a, ties = t, b, a, 1
            elif delta == 0:
                ties += 1
            if prev_a and b*prev_a < prev_b*a:
                drops += 1
        else:
            zero_a += 1
        prev_b, prev_a = b, a

    cb, ca = neg[-1], p[T]+neg[-1]
    center_max = ca > 0 and cb*best_a == best_b*ca
    print("scan", (n,L,T,T-L+1,best_t,ties,center_max,
                   10**12*best_b//best_a,first_b,positive_b,drops,zero_a,min_t),
          flush=True)
    if n == 61 or not center_max:
        print("exact (n,t,B,A):", (n,best_t,best_b,best_a), flush=True)
        print("minimum (n,t,coefficient):", (n,min_t,min_p), flush=True)
    return True

print("scan fields: n,L,T,count,first_argmax,ties,center_max,"
      "floor(10^12*max_ratio),first_B_positive,count_B_positive,"
      "adjacent_ratio_drops,count_A_zero,argmin_coefficient", flush=True)
start = monotonic()
g = initial_box(305)
for n in range(61, 91):
    tick = monotonic()
    if n > 61:
        next_box(g, 5*(n-1))
    if not scan(n, g):
        break
    if monotonic()-start + max(20, 1.6*(monotonic()-tick)) > 255:
        break
```
