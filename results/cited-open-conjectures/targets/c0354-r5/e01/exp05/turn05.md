```python
from math import comb
from functools import cache
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

@cache
def tail(d, h):
    return sum(comb(d, i) for i in range(max(h, 0), d + 1))

@cache
def bins(d, cap):
    h = min(d, cap)
    return [comb(d, i) for i in range(h)] + [tail(d, h)]

def kat(d):
    m = d - d % 2
    return tail(m, m // 2 + 1) << (d - m)

def upper(a, k, b, goal=None):
    cx, cy = (a+k+3)//2, (b+k+3)//2
    xm, ym = (a+2)//2, (b+2)//2
    totals = [tail(a+k, cx)*tail(b, ym), tail(a, xm)*tail(b+k, cy)]
    total = sum(totals)
    if min(totals) == 0 or (goal is not None and total < goal):
        return total, 0, 1

    wx, wy = bins(a, cx), bins(b, cy)
    sides = []
    for z in (0, 1):
        profiles, ws = [], []
        for j in range(k+1):
            c = comb(k, j)
            for x in range(max(0, xm if z else cx-j), len(wx)):
                w = wx[x]*c
                for y in range(max(0, cy-k+j if z else ym), len(wy)):
                    profiles.append((x, j, y))
                    ws.append(w*wy[y])
        assert sum(ws) == totals[z]
        sides.append((np.asarray(profiles).T, ws))
    (l, wl), (r, wr) = sides

    # Keep small instances exact. In larger ones D times the integral flow
    # is a feasible unscaled flow and certifies a deletion lower bound.
    D = 1 if total < 2**30 else 1 << (total.bit_length()-24)
    lw, rw = [w//D for w in wl], [w//D for w in wr]
    hard = 1+sum(lw)+sum(rw)
    left = np.arange(len(wl))
    right = len(wl)+np.arange(len(wr))
    lo, hi = r.min(axis=1), r.max(axis=1)
    dims = tuple(hi+1-lo)
    grid = np.arange(np.prod(dims)).reshape(dims)+len(wl)+len(wr)
    gsize = grid.size
    s = int(grid.max())+1+gsize
    t = s+1
    rows, cols, caps = [], [], []
    def add(u, v, c=hard):
        rows.append(np.ravel(u))
        cols.append(np.ravel(v))
        caps.append(np.broadcast_to(c, (np.size(u),)))
    add(np.full(len(wl), s), left, lw)
    add(right, np.full(len(wr), t), rw)

    for u, v in ((grid[1:,:,:], grid[:-1,:,:]),
                 (grid[:,1:,:], grid[:,:-1,:]),
                 (grid[:,:,:-1], grid[:,:,1:])):
        add(u, v)
        add(v+gsize, u+gsize)
    at = grid[tuple(r-lo[:,None])]
    add(at, right)
    add(at+gsize, right)

    # A conflict means the three block contributions sum to at most one.
    # Each allocation below describes one orthant of conflicting profiles.
    for dx, dj, dy in ((1,0,0), (0,1,0), (0,0,1)):
        for mode in (0, 1):
            if mode == 0:
                v = np.array([a+dx, k+dj, b-dy])[:,None]-l
                ok = (v[0]>=lo[0]) & (v[1]>=lo[1]) & (v[2]<=hi[2])
            else:
                v = np.array([a-dx, k-dj, b+dy])[:,None]-l
                ok = (v[0]<=hi[0]) & (v[1]<=hi[1]) & (v[2]>=lo[2])
            pos = np.clip(v[:,ok], lo[:,None], hi[:,None])-lo[:,None]
            add(left[ok], grid[tuple(pos)]+mode*gsize)

    cap = coo_matrix((np.concatenate(caps),(np.concatenate(rows),np.concatenate(cols))),
                     shape=(t+1,t+1),dtype=np.int64).tocsr()
    cap.data = np.minimum(cap.data, hard)
    ans = maximum_flow(cap, s, t)
    f = int(ans.flow_value)
    balance = np.asarray(ans.flow.sum(axis=1)).ravel()
    assert balance[s] == f and balance[t] == -f and not balance[:s].any()
    assert (ans.flow + ans.flow.T).nnz == 0 and (ans.flow-cap).max() <= 0
    return total-D*f, D*f, D

u, f, d = upper(13, 3, 13)
print("n=30 unscaled check: size, cut, D", u, f, d, flush=True)
assert d == 1 and u == 170532508-9355632
u, f, d = upper(31, 3, 31)
assert f <= 2748065119551322245 and 13192988354997684091 <= u < 13710104091438087346
print("n=66 focal: exact optimum, certified upper", 13192988354997684091, u, flush=True)

for n, earlier_gap in [(66,-517115736440403255), (65,-546336607968090000),
                       (67,-2155019364954538830)]:
    prod = max(kat(d)*kat(n-d) for d in range(2,n-1))
    pivot = prod+earlier_gap
    worst = (-1,None)
    unresolved = []
    tested = flows = 0
    for k in range(10,n):
        for a in range((n-1-k)//2+1):
            b = n-1-k-a
            u, f, d = upper(a,k,b,pivot)
            tested += 1
            flows += f > 0
            worst = max(worst,(u,(a,k,b)))
            if u >= pivot:
                unresolved.append((a,k,b,u-prod))
    print("n", n, "k>=10 split representatives", tested, "nonzero flow bounds", flows,
          "largest upper bound and split", worst, "benchmark", prod,
          "best exact size for k=2..9", pivot, "not excluded at pivot",
          len(unresolved), unresolved[:20], flush=True)
```
