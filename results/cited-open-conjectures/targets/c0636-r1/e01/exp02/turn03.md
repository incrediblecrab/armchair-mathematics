```python
from collections import defaultdict
from operator import mul
from mpmath import iv
import numpy as np

iv.dps = 60

def floor_cert(x):
    lo, hi = int(x.a), int(x.b)
    assert 0 <= lo == hi
    return lo

def parameters(h):
    H = iv.mpf(h)
    L = iv.log(H)
    return floor_cert(H*(L-iv.log(L))/25), floor_cert(iv.pi**2*H**2/6)

groups = defaultdict(list)
for h in range(2, 601):
    n, k = parameters(h)
    if 61 <= n <= 80:
        groups[n].append((h, k))
assert sorted(groups) == list(range(61, 81))
hs = [h for g in groups.values() for h, k in g]
assert hs == list(range(min(hs), max(hs)+1))
K = max(k for g in groups.values() for h, k in g)

def multiply(x, d):
    if d < len(x):
        x[d:] = x[d:] - x[:-d]

def divide(x, d):
    stop = len(x)//d*d
    if stop:
        rows = x[:stop].reshape(-1, d)
        np.add.accumulate(rows, axis=0, out=rows)
        rem = len(x)-stop
        if rem:
            x[stop:] += x[stop-d:stop-d+rem]

m = 5*min(groups)
x = np.zeros(K+1, dtype=object)
x[0] = 1
for j in range(1, m+1):
    y = x[:min(K, 5*m*j)+1]
    divide(y, j)
    multiply(y, 5*m+j)
multiply(x, 1)
multiply(x, 1)
divide(x, 2*m-1)
divide(x, 3*m-1)

records = []
for n, g in sorted(groups.items()):
    if 5*n != m:
        M = 5*n
        # The Gaussian part changes by Q_(6M) Q_m Q_(5m) / (Q_(6m) Q_M Q_(5M)).
        for d in (2*m-1, 3*m-1, *range(6*m+1, 6*M+1)):
            multiply(x, d)
        for d in (2*M-1, 3*M-1, *range(m+1, M+1), *range(5*m+1, 5*M+1)):
            divide(x, d)
        m = M

    v = np.full(max(k for h, k in g)+1, -2, dtype=np.int64)
    assert sum(range(1, m+1))+sum(range(5*m+1, 6*m+1))+5*m+2 < 2**63
    for d in (*range(1, m+1), 2*m-1, 3*m-1):
        v[d::d] += d
    for d in range(5*m+1, 6*m+1):
        v[d::d] -= d
    v = v.tolist()

    for h, k in g:
        assert 2 <= k <= 5*m*m-5*m+2
        pk, rem = divmod(sum(map(mul, v[1:k+1], x[k-1::-1])), k)
        assert rem == 0 and pk == x[k]
        records.append((h, n, k, pk))
        if pk <= 0:
            print("nonpositive:", records[-1], flush=True)
    print("n", n, "h", g[0][0], "through", g[-1][0],
          "positive", sum(x[k] > 0 for h, k in g), "of", len(g), flush=True)

print("tested", len(records), "distinct h; successive strict increases",
      sum(r[3] < s[3] for r, s in zip(records, records[1:])), "of", len(records)-1)
print("minimum (h,n,k,p_k):", min(records, key=lambda r:r[3]))
print("maximum (h,n,k,p_k):", max(records, key=lambda r:r[3]))
```
