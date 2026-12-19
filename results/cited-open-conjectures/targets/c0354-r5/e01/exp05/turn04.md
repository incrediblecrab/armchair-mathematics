```python
from math import comb
from functools import cache
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

@cache
def kat(d):
    m = d - d % 2
    return sum(comb(m,i) for i in range(m//2+1,m+1)) << (d-m)

@cache
def weights(d,cap):
    h = min(d,cap)
    return [comb(d,i) for i in range(h)] + [sum(comb(d,i) for i in range(h,d+1))]

def pools(a,k,b):
    cx,cy = (a+k+3)//2,(b+k+3)//2
    wx,wy = weights(a,cx),weights(b,cy)
    sides = []
    for z in (0,1):
        profiles,ws = [],[]
        for j in range(k+1):
            xm = (a+2)//2 if z else cx-j
            ym = cy-k+j if z else (b+2)//2
            c = comb(k,j)
            for x in range(max(0,xm),len(wx)):
                w = wx[x]*c
                for y in range(max(0,ym),len(wy)):
                    profiles.append((x,j,y))
                    ws.append(w*wy[y])
        sides.append((profiles,ws))
    return sides

def upper(a,k,b,goal=None):
    (L,wl),(R,wr) = pools(a,k,b)
    total = sum(wl)+sum(wr)
    if not L or not R or (goal is not None and total<goal):
        return total,0,1

    # A flow on weights floor(w/D), multiplied by D, is an exactly
    # feasible flow on the original integer weights, not a rounded estimate.
    D = 1 << max(0,total.bit_length()-24)
    lw,rw = [w//D for w in wl],[w//D for w in wr]
    hard = 1+sum(lw)+sum(rw)
    left = np.arange(len(L))
    right = len(L)+np.arange(len(R))
    l = np.asarray(L).T
    r = np.asarray(R).T
    lo,hi = r.min(axis=1),r.max(axis=1)
    dims = tuple(hi+1-lo)
    grid = np.arange(np.prod(dims)).reshape(dims)+len(L)+len(R)
    gsize = grid.size
    s,t = int(grid.max()+1+gsize), int(grid.max()+2+gsize)
    rows,cols,caps = [],[],[]
    def add(u,v,c=hard):
        rows.append(np.ravel(u))
        cols.append(np.ravel(v))
        caps.append(np.broadcast_to(c,(np.size(u),)))
    add(np.full(len(L),s),left,lw)
    add(right,np.full(len(R),t),rw)

    # A grid node represents all right profiles below it in (x,j,-y)
    # for intersection conflicts, or above it for omission conflicts.
    for u,v in ((grid[1:,:,:],grid[:-1,:,:]), (grid[:,1:,:],grid[:,:-1,:]),
                (grid[:,:,:-1],grid[:,:,1:])):
        add(u,v)
        add(v+gsize,u+gsize)
    at = grid[tuple(r-lo[:,None])]
    add(at,right)
    add(at+gsize,right)

    # The sum of three nonnegative integer deficits is <=1 iff they fit
    # one of these three allocations. Clipping is only to the grid boundary.
    for dx,dj,dy in ((1,0,0),(0,1,0),(0,0,1)):
        for mode in (0,1):
            if mode==0:
                v = np.array([a+dx,k+dj,b-dy])[:,None]-l
                ok = (v[0]>=lo[0]) & (v[1]>=lo[1]) & (v[2]<=hi[2])
            else:
                v = np.array([a-dx,k-dj,b+dy])[:,None]-l
                ok = (v[0]<=hi[0]) & (v[1]<=hi[1]) & (v[2]>=lo[2])
            pos = np.clip(v[:,ok],lo[:,None],hi[:,None])-lo[:,None]
            add(left[ok],grid[tuple(pos)]+mode*gsize)
    cap = coo_matrix((np.concatenate(caps),(np.concatenate(rows),np.concatenate(cols))),
                     shape=(t+1,t+1),dtype=np.int64).tocsr()
    cap.data = np.minimum(cap.data,hard)
    ans = maximum_flow(cap,s,t)
    f = int(ans.flow_value)
    balance = np.asarray(ans.flow.sum(axis=1)).ravel()
    assert balance[s]==f and balance[t]==-f and not balance[:s].any()
    assert (ans.flow-cap).max()<=0
    return total-D*f,D*f,D

# Check the compact network on a case whose capacities need no scaling,
# then check the certified upper bound against the exact focal computation.
u,f,d = upper(13,3,13)
assert d==1 and u==170532508-9355632
u,f,d = upper(31,3,31)
assert f<=2748065119551322245 and 13192988354997684091<=u<13710104091438087346
print("compact-network checks passed; focal [known size, certified upper]",
      [13192988354997684091,u],flush=True)

for n,earlier_gap in [(66,-517115736440403255),(65,-546336607968090000),
                      (67,-2155019364954538830)]:
    prod = max(kat(d)*kat(n-d) for d in range(2,n-1))
    pivot = prod+earlier_gap  # best exact size for 2<=k<=9 in output 2
    worst = (0,None)
    not_below_pivot = []
    tested = flows = 0
    for k in range(10,n):
        for a in range((n-1-k)//2+1):
            b = n-1-k-a
            u,f,d = upper(a,k,b,pivot)
            tested += 1
            flows += f>0
            if u>worst[0]:
                worst = (u,(a,k,b))
            if u>=pivot:
                not_below_pivot.append((a,k,b,u-prod))
    print("n",n,"k>=10 symmetry representatives",tested,"nonzero flow bounds",flows,
          "largest certified upper bound and split",worst,"product",prod,
          "not certified strictly below previous k>=2 best",len(not_below_pivot),
          not_below_pivot[:12],flush=True)
```
