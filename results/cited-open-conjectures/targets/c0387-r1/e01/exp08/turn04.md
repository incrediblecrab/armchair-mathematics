```python
from math import comb
from time import monotonic
import numpy as np

def hex(k, N):
    if k == 0:
        return [1]*(N+1)
    reps = [(a,k-r-a,r) for r in range((k+2)//3,k+1)
            for a in range(max(0,k-2*r),(k-r)//2+1)]
    index = {x:i for i,x in enumerate(reps)}
    a,b,r = np.array(reps).T
    r0 = int(r[0])
    R = np.arange(r0,k+1)
    Z = k-r0
    m = r-r0
    starts = np.flatnonzero(np.r_[True,m[1:] != m[:-1]])
    mult = np.array([6 if x<y<z else 1 if x==z else 3 for x,y,z in reps])
    # Aggregate v over ordered triples with prescribed maximum and first coordinate.
    entries = []
    for x in range(Z):
        for y in range(k-x+1):
            t = tuple(sorted((x,y,k-x-y)))
            entries.append(((t[2]-r0)*Z+x,index[t]))
    entries.sort()
    if entries:
        keys, which = np.array(entries).T
        groups = np.flatnonzero(np.r_[True,keys[1:] != keys[:-1]])
        slots = keys[groups]
    rows = np.arange(len(R))[:,None]
    shifts = np.maximum(0,k-R[:,None]-np.arange(Z+1))
    take = [(m,np.minimum(t,Z)) for t in (a,b,r)]
    def step(v):
        W = np.add.reduceat(mult*v,starts)
        base = (k-R+1)*W.cumsum()
        base[:-1] += ((k-R+1)*W)[:0:-1].cumsum()[::-1]
        V = np.zeros((len(R),Z),dtype=object)
        if entries:
            V.flat[slots] = np.add.reduceat(v[which],groups)
        f = np.zeros((len(R),Z+1),dtype=object)
        f[:,1:] = V.cumsum(axis=1).cumsum(axis=1)
        # f[r,z] sums (z-b_i)_+ times the input weights at maximum r.
        U = f.cumsum(axis=0)[rows,shifts]
        U[:-1] += f[rows,shifts][:0:-1].cumsum(axis=0)[::-1]
        return base[m]-U[take[0]]-U[take[1]]-U[take[2]]

    # With h=k-max(max(a),max(b)), at most one a_i+b_i is < h:
    # any pair sums to >= 2h. Thus T_ab=1+h-sum_i(h-a_i-b_i)_+.
    if k <= 6:
        from itertools import permutations
        def weight(x,y):
            r0,r1,r2 = (k-t for t in x)
            c0,c1,c2 = (k-t for t in y)
            return max(0,1+min(r0,c1,c0+c1-r2)-max(0,c1-r2,c0+c1-r1-r2))
        probe = list(range(1,len(reps)+1))
        brute = [sum(w*sum(weight(x,y) for y in set(permutations(t)))
                     for t,w in zip(reps,probe)) for x in reps]
        assert list(step(np.array(probe,dtype=object))) == brute
    v = np.ones(len(r),dtype=object)
    L = [None]*(N+1)
    for n in range(1,N+1,2):
        w = step(v)
        if k <= 3*n//2+1:
            L[n] = (mult*v) @ w
        if n+1 <= N and k <= 3*(n+1)//2+1:
            L[n+1] = (mult*w) @ w
        v = w
    return L

N = 120
data = [[] for _ in range(N+1)]
t0 = monotonic()
for k in range(3*N//2+2):
    vals = hex(k,N)
    for n in range(1,N+1):
        if k <= 3*n//2+1:
            data[n].append(vals[n])
    if k%30 == 0:
        print("hex margin",k,"seconds",round(monotonic()-t0,1),flush=True)
    if monotonic()-t0 > 237:
        break
zeros, neg, higher, last = [], [], 0, 0
for n in range(1,N+1):
    s = 3*n
    q = s//2
    L = data[n]
    if len(L)<q+2:
        break
    d = s+2
    h = [sum((-1)**j*comb(d+1,j)*L[i-j] for j in range(i+1)) for i in range(q+2)]
    g = []
    for i in range(q+1):
        g.append(h[i]-sum(x*comb(s-2*j,i-j) for j,x in enumerate(g)))
    assert g[1] == 3**(n+1)-6*n-3
    assert h[q+1] == sum(x*comb(s-2*j,q+1-j) for j,x in enumerate(g))
    if n==2:
        assert g==[1,12,30,10]
    zeros.extend((n,i) for i,x in enumerate(g) if not x)
    neg.extend((n,i,x) for i,x in enumerate(g) if x<0)
    higher += q-1
    last = n
    top = g[-1]
    if n in (31,60,90,120) or min(g)<0:
        print("hex",n,"gamma_2 =",g[2],"top index",q,"top =",top,flush=True)
print("complete hex n=1..",last,"higher coefficients",higher,
      "zeros",zeros,"negative",neg,"last top",top,flush=True)
```
