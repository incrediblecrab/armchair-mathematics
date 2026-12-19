```python
from collections import Counter
from itertools import product
from math import perm, prod, factorial
from time import monotonic
import numpy as np

# Keep 35,17,37,18 at powers 1,2,1,1. Let BOTH 13 and 57 have
# arbitrary independent powers A,C, and let every row offset vary.
# Try to certify the full separator sum, not individual allocations.
cross = (1,2,1,1)
arrows = ((0,1),(1,2),(2,0),(2,3),(3,4),(4,2),(4,5))
paths = ((1,2,3),(0,2,4,5),(1,2,4,5),(0,2,4))
pool = Counter({(0,)*6:1})
for path,n in zip(paths,cross):
    H = []
    for bits in product(range(2),repeat=len(path)):
        p = tuple(dict(zip(path,bits)).get(j,0) for j in range(6))
        if all(p[i]>=p[j] for i,j in arrows if i in path and j in path):
            H.append(p)
    for _ in range(n):
        tmp = Counter()
        for h,c in pool.items():
            for p in H:
                tmp[tuple(a+b for a,b in zip(h,p))] += c
        pool = tmp

def cats(x,y,u,v,w):
    return (-x,x-y,y,-u,u-v,v-w,w)
d = cats(-1,0,1,0,1)
def falling(n,k):
    return perm(n,k) if 0<=k<=n else 0

def certify(z,deadline):
    tab = {cats(x,y,u,v,w):c for (x,y,zz,u,v,w),c in pool.items() if z==zz}
    l,h = tuple(map(min,zip(*tab))),tuple(map(max,zip(*tab)))
    width = [b-a for a,b in zip(l,h)]
    deg = [2*(a+abs(b)) for a,b in zip(width,d)]
    # At height (x,y,z,u,v,w) the seven background category sizes are
    # n=(A-x,x-y,y,C-u,u-v,v-w,w). Put k=n-l+abs(d).
    # All three coefficients have common multiplier A! C! / prod(k_j!).
    # Their residual polynomials are P_q(k)=prod(k_j)_[b_j] G(k-b),
    # b_j=|d_j|-q*d_j, G(k)=sum_t c_t prod(k_j)_[t_j-l_j].
    # A negative k_j forces all three entries to vanish.
    outer = max(range(7),key=lambda j:deg[j])
    ax = [outer]+[j for j in range(7) if j!=outer]
    g = np.zeros(tuple(width[j]+1 for j in ax),dtype=object)
    for t,c in tab.items():
        g[tuple(t[j]-l[j] for j in ax)] = c
    dims = [deg[j]+1 for j in ax]
    matrices = [np.array([[falling(k,a) for a in range(width[j]+1)]
                          for k in range(deg[j]+1)],dtype=object) for j in ax]
    bs = [[abs(d[j])-q*d[j] for j in ax] for q in (-1,0,1)]
    mults = []
    for b in bs:
        dst = tuple(slice(a,None) for a in b[1:])
        src = tuple(slice(None,-a or None) for a in b[1:])
        fac = 1
        for j,(a,N) in enumerate(zip(b[1:],dims[1:])):
            if a:
                shp = [1]*6
                shp[j] = N-a
                fac = fac*np.array([falling(k,a) for k in range(a,N)],
                                   dtype=object).reshape(shp)
        mults.append((dst,src,fac))

    def evalG(k):
        v = matrices[0][k] @ g.reshape(width[outer]+1,-1)
        v = v.reshape(g.shape[1:])
        for j in sorted(range(6),key=lambda j:-width[ax[j+1]]):
            a = np.moveaxis(v,j,0)
            s = (dims[j+1],)+a.shape[1:]
            v = np.moveaxis((matrices[j+1]@a.reshape(a.shape[0],-1)).reshape(s),0,j)
        return v

    # Newton coefficients are iterated forward differences at zero.
    # Their signs certify the determinant throughout the nonnegative lattice.
    def differences(v):
        for j in range(6):
            a = np.moveaxis(v,j,0)
            for s in range(1,len(a)):
                a[s:] = a[s:]-a[s-1:-1]

    print("start z",z,"crossing terms",len(tab),"degrees",deg,
          "Newton grid",prod(dims),flush=True)
    gs,prev = {},[]
    neg = pos = 0
    worst = None
    for i in range(dims[0]):
        if monotonic()>deadline:
            print("partial slab only; slices",i,"of",dims[0],flush=True)
            return False
        gs[i] = evalG(i)
        gs.pop(i-3,None)
        ps = []
        for b,(dst,src,fac) in zip(bs,mults):
            v = np.zeros(tuple(dims[1:]),dtype=object)
            if i>=b[0]:
                v[dst] = gs[i-b[0]][src]*fac*falling(i,b[0])
            ps.append(v)
        q = ps[1]*ps[1]-ps[0]*ps[2]
        del ps,v
        assert np.min(q)>=0, ("negative raw grid determinant",z,i)
        differences(q)
        for j,a in enumerate(prev):
            r = q-a
            prev[j] = q
            q = r
        prev.append(q)
        pos += int(np.count_nonzero(q>0))
        neg += int(np.count_nonzero(q<0))
        val = np.min(q)
        if val<0 and (worst is None or val<worst[0]):
            ind = (i,)+tuple(map(int,np.unravel_index(np.argmin(q),q.shape)))
            ind = tuple(ind[ax.index(j)] for j in range(7))
            worst = (val,ind)
    print("z",z,"Newton coefficients (positive, zero, negative)",
          (pos,prod(dims)-pos-neg,neg),"most negative",worst,
          "CERTIFIED ALL A,C AND ALL OFFSETS" if not neg else "inconclusive basis",
          flush=True)
    return True

end = monotonic()+265
for z in (2,3,1,4,0,5):
    if not certify(z,end):
        break
```
