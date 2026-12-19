```python
from itertools import combinations
from functools import lru_cache
from math import gcd, isqrt
import numpy as np

W = 56
rows = []
for a, b, c in combinations(range(1, W + 1), 3):
    bits = 1 | (1 << a) | (1 << b) | (1 << c)
    for j, s, t in ((a, b, c), (b, a, c), (c, a, b)):
        rows.append((0, j, s, t, c, bits))
        rows.append((s, t, 0, j, c, bits))
assert len(rows) == 166320
P, R, U = np.array([(j-i, t-s, s+t-i-j) for i,j,s,t,_,_ in rows],
                   dtype=np.int64).T.copy()
P2, R2, U2 = P*P, R*R, U*U

@lru_cache(maxsize=32768)
def square_mask(A, B):
    # For A>0, the original progression is a rational square times
    # A*(A+nB), since position 0 is an anchor. For A=0, B is a hit index.
    base, step = (A*A, A*B) if A else (0, B)
    lo = max(-W, -(base // step))
    return sum(1 << bit for bit, v in
               enumerate(range(base + lo*step, base + (W+1)*step, step), W+lo)
               if isqrt(v)**2 == v)

hist = [[0]*58 for _ in range(7)]
solutions = [0]*7
window = (1 << 57) - 1
best = -1
witness = None

def count_solution(idx, h, k, L, M):
    global best, witness
    assert 0 < L <= 6*M
    g = gcd(L, M)
    L, M = L//g, M//g
    tier = (L+M-1)//M
    i,j,s,t,span,anchors = rows[idx]
    # Multiply the requested rational progression by (2*h*M)^2.
    q = 4*h*h*M*L
    a = (h*h*M - L*(j-i))**2 - i*q
    assert a >= 0 and isqrt(a)**2 == a
    if a:
        g = gcd(a,q)
        mask = square_mask(a//g, q//g)
    else:
        mask = square_mask(0, j if i == 0 else t)
    assert ((mask >> W) & anchors) == anchors
    solutions[tier] += 1
    for offset in range(57-span):
        m = ((mask >> (W-offset)) & window).bit_count()
        hist[tier][m] += 1
        start = a-offset*q
        if m > best or (m == best and (q, abs(start)) < (witness[1], abs(witness[0]))):
            best = m
            hits = [(n, isqrt(v)) for n in range(57)
                    if (v := start+n*q) >= 0 and isqrt(v)**2 == v]
            assert len(hits) == m
            witness = (start, q, hits, (h,k,L,M),
                       tuple(x+offset for x in (i,j,s,t)))

# x=hk/lambda satisfies C*x^2 - 2*hk*U*x + h^2*R^2-k^2*P^2=0.
# At h=k=1 this is linear. Unorder the two pairs in this case only.
for idx,(i,j,s,t,_,_) in enumerate(rows):
    if i != 0:
        continue
    L, M = 2*(s+t-i-j), (t-s)**2-(j-i)**2
    assert L or M
    if M < 0:
        L, M = -L, -M
    if 0 < L <= 6*M:
        count_solution(idx, 1, 1, L, M)

# k>=h+1 implies 2*k-1 <= k^2-h^2; also k<=hk.
ratios = [(h,k) for k in range(2,673) for h in range(1,k)
          if (k*k-h*h <= 1344 or h*k <= 672) and gcd(h,k) == 1]
assert (672**2*112)**2 + 672**4*56**2 < 2**53
for h,k in ratios:
    hk, C = h*k, k*k-h*h
    d = (hk*hk)*U2 + (C*k*k)*P2 - (C*h*h)*R2
    nonneg = np.maximum(d, 0)
    root = np.sqrt(nonneg).astype(np.int64)
    rem = nonneg - root*root
    # Certify every sqrt estimate by integer inequalities; repair if needed.
    bad = (rem < 0) | (rem > 2*root)
    if bad.any():
        root[bad] = [isqrt(v) for v in nonneg[bad].tolist()]
    ix = np.flatnonzero(d == root*root)
    r, mid = root[ix], hk*U[ix]
    L = hk*C
    for sign in (1,-1):
        den = mid + sign*r
        keep = 6*den >= L
        if sign == -1:
            keep &= r != 0
        for idx,M in zip(ix[keep].tolist(), den[keep].tolist()):
            count_solution(idx, h, k, L, M)

print("ratios including equal:", 1+len(ratios))
print("benchmark indices:", [n for n in range(57) if isqrt(1+24*n)**2 == 1+24*n])
for tier in range(1,7):
    print("ceil(lambda)", tier, "anchored solutions", solutions[tier],
          "translated windows by hit count", {m:v for m,v in enumerate(hist[tier]) if v})
print("maximum:", best, "witness (a,q,index-root pairs,(h,k,L,M),anchors):", witness)
```
