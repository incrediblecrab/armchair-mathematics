```python
from math import comb
from itertools import accumulate

def row(m):
    c = [1]
    for j in range(m):
        c.append(c[-1] * (m - j) // (j + 1))
    return c

def product_bound(n, p):
    # K[l] = sum(comb(l,j), j=0..(l-p)//2), for admissible l.
    free = (n - 2*p) % 2
    total = n - free
    K = {}
    tail = edge = 1
    for l in range(p, total - p + 1, 2):
        K[l] = tail
        r = (l - p) // 2
        if n <= 200:
            assert tail == sum(comb(l, j) for j in range(r + 1))
        tail = 4*tail + edge * (p - 1) // (r + 1)
        edge = edge * (l + 2) * (l + 1) // ((r + 1) * (l + 1 - r))
    B, neg_l = max(((K[l] * K[total-l]) << free, -l)
                   for l in K if 2*l <= total)
    return B, -neg_l, total + neg_l, free

for p in [*range(2, 25, 2), 32]:
    h, d = p*p + 1, 1
    m, s = 2*h, (h+p+1)//2
    n, k = 2*m+h, (m+h+p-d)//2
    assert 2*k == m+h+p-d and h <= k <= m
    C = row(h)
    lower = list(accumulate(row(m)))
    T = [lower[m-k+j] for j in range(h+1)]  # T[j] = T(m,k-j)
    B, l, r, free = product_bound(n, p)
    best = -1
    for b in range(s, h-d+1):
        a = h-d-b
        lam = [min(z, a) if z < s else min(z, b) for z in range(h+1)]
        assert all(lam[z]+lam[h-z] <= h-d for z in range(h+1))
        N = sum(C[z]*T[lam[z]]*T[lam[h-z]] for z in range(h+1))
        if N > best:
            best, best_b = N, b
        if N > B:
            print("COUNTEREXAMPLE", dict(p=p,n=n,m=m,h=h,d=d,k=k,
                  low=(0,a),high=(s,b),N=N,B=B,difference=N-B,
                  product_supports=(l,r),free=free), flush=True)
            raise SystemExit
    print(dict(p=p,n=n,scanned=h-d-s+1,best_b=best_b,
               low_end=h-d-best_b,high_start=s,product_supports=(l,r),
               free=free,ratio_floor_per_10000=10000*best//B,
               gap_sign=(best>B)-(best<B)), flush=True)
    if p <= 6:
        print("exact best N, B, N-B:", best, B, best-B)
```
