```python
from itertools import accumulate
from math import factorial
from time import monotonic

def dual_chow(r, m):
    c, T = [1], [[1]]
    for i in range(1, r + 1):
        a = 1 + (i - 1)*m
        c = [a*v + w for v, w in zip(c + [0], [0] + c)]
        delta = [0]*(i + 1)
        for k in range(i - 1):
            for j, v in enumerate(T[k]):
                w = c[k]*v
                delta[j + 1] += w
                delta[j + i - k] -= w
        T.append(list(accumulate(delta))[:i])
    h = T[r].copy()
    for k in range(r):
        for j, v in enumerate(T[k]):
            h[j] += c[k]*v
    assert h == h[::-1] and h[0] == c[0]
    return h

def hermite_minors(h):
    # B = (h(x)h'(y) - h'(x)h(y))/(x-y), in descending monomial order.
    # B = C Hermite(h) C^t, where the coefficients of h(x)/(x-alpha)
    # give a lower triangular change of basis C with diagonal LC(h).
    # Thus det B[:k,:k] = LC(h)^(2k) times the leading Hermite minor.
    n = len(h) - 1
    hp = [i*h[i] for i in range(1, n+1)] + [0]
    B = [[0]*n for _ in range(n)]
    for i in range(1, n+1):
        for j in range(i):
            w = h[i]*hp[j] - hp[i]*h[j]
            for t in range(i-j):
                B[n-i+t][n-1-j-t] += w
    q, out = 1, []
    for k in range(n):
        p = B[k][k]
        out.append(p)
        if p <= 0:
            return out
        for i in range(k+1, n):
            for j in range(i, n):
                b = (B[i][j]*p - B[k][i]*B[k][j]) // q
                B[i][j] = b
        q = p
    return out

def shifted_coeffs(vals):
    # Reconstruct the integer polynomial D(1+u) in ordinary powers of u.
    v, a, fac = vals, [], 1
    for j in range(len(vals)):
        if j:
            fac *= j
        q, rem = divmod(v[0], fac)
        assert rem == 0
        a.append(q)
        v = [y-x for x, y in zip(v, v[1:])]
    p = [a[-1]]
    for j in range(len(a)-2, -1, -1):
        p = [a[j] - j*p[0]] + [x-j*y for x,y in zip(p,p[1:])] + [p[-1]]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p

def eval_poly(p, u):
    v = 0
    for a in reversed(p):
        v = v*u + a
    return v

start = monotonic()
for r in range(2, 19):
    n = r - 1
    # deg_m c(i,0)<=i-1; deg_m c(i,k)<=i-k for k>0.
    # Hence each h coefficient has degree <=n, and deg D_k <=2kn.
    vals = [[] for _ in range(n)]
    for m in range(1, 2*n*n + 2):
        h = dual_chow(r, m)
        ds = hermite_minors(h)
        if ds[-1] <= 0:
            print("nonpositive pivot (r,m,k,minor,h ascending)",
                  r, m, len(ds), ds[-1], h, flush=True)
            raise SystemExit
        for k, v in enumerate(ds, 1):
            if m <= 2*k*n + 1:
                vals[k-1].append(v)
    extra = 2*n*n + 17
    check = hermite_minors(dual_chow(r, extra))
    info = []
    for k, v in enumerate(vals, 1):
        p = shifted_coeffs(v)
        assert eval_poly(p, extra-1) == check[k-1]
        info.append((len(p)-1, sum(a < 0 for a in p), sum(a == 0 for a in p)))
    print("r", r, "k with any negative shifted coefficient",
          [k for k, (_,neg,_) in enumerate(info,1) if neg],
          "total zero coefficients", sum(t[2] for t in info),
          "maximal-minor degree", info[-1][0], flush=True)
    if r in (8, 11):
        print("  degrees:", [t[0] for t in info],
              "first/last minor at m=1:", vals[0][0], vals[-1][0], flush=True)
    if monotonic() - start > 140:
        break
```
