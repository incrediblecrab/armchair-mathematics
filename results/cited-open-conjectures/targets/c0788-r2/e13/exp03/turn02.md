```python
from itertools import combinations
from math import comb
import numpy as np

def parameters(s):
    h = 4*s + 5
    m = s*h
    L, J = m-s, 4*s+1
    b0 = 2*comb(L, 2) + comb(2*s, 2) + L//2
    return h, m, 2*m, L, J, (b0//s-1) % m

# Try to dispense with fibre 4 entirely. Starting from (L,L,0,0,2s),
# remove x,y points from fibres 1,2, add c to fibre 3 and z to fibre 5.
# Then x=c+z-y; quotient cancellation requires y even and
# (h-2)y+z = (u-1)c mod n.
for s in range(2, 513):
    h,m,n,L,J,_ = parameters(s)
    c = 8*s
    assert 0 < c < L and c-2*s-6*s >= 0 and c+2*s+1 <= L
    assert c*(L-c) >= m-1
    centers = sorted({((h-2)*y) % n for y in range(0,6*s+1,2)})
    gap = max(b-a for a,b in zip(centers, centers[1:] + [n]))
    assert gap == 4*s
print("fixed c=8s, no fibre 4: cyclic maximum gap exactly 4s for 2 <= s <= 512")

s = 1
h,m,n,L,J,_ = parameters(s)
best = {}
for u in range(2,n):
    for c in range(1,L):
        for y in range(0,L+1,2):
            for z in range(-2*s,2*s+2):
                x = c+z-y
                if not 0 <= x <= L or ((h-2)*y+z-(u-1)*c) % n:
                    continue
                W = x*(L-x)+y*(L-y)+c*(L-c)+(2*s+z)*(J-2*s-z)
                if u not in best or W > best[u][0]:
                    best[u] = (W,(L-x,L-y,c,0,2*s+z))
print("s=1 third-fibre-only: missing heights", sorted(set(range(2,n))-best.keys()))
print("s=1 minimum over u of best width, height, occupancy:",
      min((w,u,k) for u,(w,k) in best.items()))

def direct(s,u,v):
    h,m,n,L,J,a1 = parameters(s)
    lengths = (L,L,L,L,J)
    ys, rs, starts = (1,h-1,u,v,0), (0,1,0,1,0), (a1,0,0,0,0)
    pts = [((r+2*(a+j)) % n,y)
           for r,y,a,l in zip(rs,ys,starts,lengths) for j in range(l)]
    assert len(set(pts)) == len(pts) == 2*n+1
    dp = np.zeros((n+1,n,n), dtype=np.int64 if comb(len(pts),n)<2**63 else object)
    dp[0,0,0] = 1
    for i,(x,y) in enumerate(pts,1):
        t = min(i,n)
        dp[1:t+1] += np.roll(dp[:t], (x,y), axis=(1,2))
    N = int(dp[n,0,0])
    B = int(dp[n,::2,0].sum())
    E = 0
    for i,j in combinations(range(4),2):
        if L*(ys[i]+ys[j]) % n:
            continue
        b = L*(starts[i]+starts[j])+2*comb(L,2)+comb(2*s,2)+L*(rs[i]+rs[j])//2
        if (-b)%m > 2*s*(J-2*s):
            E += comb(J,2*s)
    assert int(dp[n].sum()) == comb(len(pts),n)
    return N,B,E

out = [(direct(1,u,v),u,v) for u in range(2,18) for v in range(18) if v!=8]
print("s=1 full group-ring census: cases, min and max (N,B,E),u,v:",
      len(out), min(out), max(out))
for s,u,v in [(1,2,9),(2,25,13)]:
    N,B,E = direct(s,u,v)
    print("s,u,v,N,B,E,B-E:",s,u,v,N,B,E,B-E)
```
