```python
from itertools import combinations, combinations_with_replacement
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def union(it):
    return reduce(or_, it, 0)

def test():
    # A triangle-meeting square seed: 0,1,3,2 in the folded 5-cube
    # (Cayley generators 1,2,4,8,15 on four binary coordinates).
    # Complete each base vertex to a C4. Beyond two frozen guards, two
    # adjacent untouched bags supply a common evasion arena, not merely a
    # hole: no external base vertex sees both bags. Test this prediction
    # against the exact frozen-guard fixed point for EVERY placement.
    B = 16
    m = 4
    n = B*m
    V = (1<<n)-1
    V0 = (1<<B)-1
    gen = (1,2,4,8,15)
    A0 = [sum(1<<(i^d) for d in gen) for i in range(B)]
    N0 = [a|1<<i for i,a in enumerate(A0)]
    A = [union(15<<(4*j) for j in bits(A0[i//4])) |
         (1<<(4*(i//4)+(i+1)%4)) | (1<<(4*(i//4)+(i-1)%4)) for i in range(n)]
    N = [a|1<<i for i,a in enumerate(A)]
    adj = [tuple(bits(s)) for s in N]
    D = (0,4,12,8)
    assert union(N[i] for i in D)==V
    assert all(union(N0[i] for i in t)!=V0 for t in combinations(range(B),3))
    assert A[D[0]] & A[D[1]], "the marked minimum biclique must meet a triangle"

    # Every dominating paw would project to four distinct bags (no base
    # dominating triple), whose base graph would then contain a triangle.
    assert not any(A0[i]&A0[j] for i in range(B) for j in bits(A0[i]))
    counts = [0]*6
    def path(v,d,av):
        counts[d-1] += 1
        t = av&A[v]
        if d==5:
            counts[5] += t.bit_count()
        else:
            for j in bits(t):
                path(j,d+1,av&~N[v])
    holes = [0,0]
    def rim(first,v,d,av,covered):
        if d==5:
            t = A[first]&A[v]&av
            holes[0] += t.bit_count()
            holes[1] += sum((covered|N[j])==V for j in bits(t))
        else:
            for j in bits(av&A[v]&~A[first]):
                rim(first,j,d+1,av&~N[v],covered|N[j])
    for i in range(n):
        path(i,1,V^(1<<i))
        for j in bits(A[i]):
            rim(i,j,2,V^(1<<i)^(1<<j),N[i]|N[j])
    assert counts[-1]==0 and all(h%12==0 for h in holes)
    print("order, edges, D, oriented path counts P1..P6, C6, dominating C6:",
          n,sum(a.bit_count() for a in A)//2,D,counts,holes[0]//12,holes[1]//12,flush=True)

    @lru_cache(maxsize=40000)
    def spread(s):
        return union(N[i] for i in bits(s))

    U = np.uint64
    F = np.zeros((n,n,n),dtype=U)
    H = np.zeros((n,n),dtype=U)
    prof = Counter()
    mismatches = 0
    for a,b in combinations_with_replacement(range(n),2):
        rem = V & ~(N[a]|N[b])
        safe = [rem & ~s for s in N]
        untouched = V0 & ~(N0[a//4]|N0[b//4])
        H[a,b] = H[b,a] = U(union(15<<(4*i) for i in bits(untouched)))
        arena = union(15<<(4*i) for i in bits(untouched) if A0[i]&untouched)
        x = safe
        d = 0
        while True:
            w = [spread(s) for s in x]
            y = [reduce(and_,(w[j] for j in adj[i]),s) if s else 0
                 for i,s in enumerate(safe)]
            if y==x:
                break
            x = y
            d += 1
        mismatches += sum(t!=(s&arena) for t,s in zip(x,safe))
        F[a,b,:] = F[b,a,:] = np.array(x,dtype=U)
        prof[d] += 1
    print("frozen guard pairs by rounds; individual mobile fibers differing from"
          " the untouched-edge criterion:",sorted(prof.items()),mismatches,flush=True)

    z = np.array(N,dtype=U)
    safe = U(V) ^ (z[:,None,None]|z[None,:,None]|z[None,None,:])
    joint = F & F.transpose(0,2,1) & F.transpose(2,1,0)
    rooted = safe & H[:,:,None] & H[:,None,:] & H[None,:,:]
    assert not np.any(joint & ~rooted)
    def step(x,safe):
        w = np.zeros_like(x)
        for i in range(n):
            np.bitwise_or(w,z[i],out=w,where=(x&U(1<<i))!=0)
        for axis in range(x.ndim):
            u = np.moveaxis(w,axis,0)
            w = np.moveaxis(np.stack([np.bitwise_and.reduce(u[list(t)],axis=0)
                                      for t in adj]),0,axis)
        return w&safe
    def stats(x):
        inds = tuple(np.array(list(combinations_with_replacement(range(n),x.ndim))).T)
        t = x[inds]
        return sum(int(s).bit_count() for s in t),int(np.count_nonzero(t)),len(t)
    def fixed(s):
        x = s
        hist = []
        while True:
            hist.append(stats(x)[:2])
            y = step(x,s)
            if np.array_equal(x,y):
                return hist
            x = y
    for name,x in (("rooted holes",rooted),("joint exact stationary guards",joint)):
        y = step(x,safe)
        print(name,"states/fibers/total before and after one unrestricted move:",
              stats(x),stats(y),"viable starts opposite each marked omission:",
              [list(bits(int(y[D[:i]+D[i+1:]]))) for i in range(4)],flush=True)
    print("unrestricted three-cop fixed point:",fixed(safe),flush=True)
    print("unrestricted two-cop fixed point:",fixed(U(V)^(z[:,None]|z[None,:])),flush=True)

test()
```
