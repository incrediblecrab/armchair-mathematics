```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np
from scipy.optimize import linprog

def test(h, samples):
    k = 4*h-1
    d = (np.arange(k)[None,:]-np.arange(k)[:,None]) % k
    A = ((h <= d) & (d <= k-h)).astype(np.int64)
    J = np.ones_like(A)
    pool = []
    def add(M):
        assert np.issubdtype(M.dtype, np.integer)
        pool.append(M.astype(np.int32))
    # Proper four-coloring by consecutive groups of at most h.
    # Ando--Lin gives s+ <= (3/4) w^T A w.
    add(16*J-27*A)
    add(4*J-9*A)
    # In the plane of a regular simplex let 3<e_i,e_j> = 3 delta_ij - 1.
    # A row V specifies a vector sum_j V_j e_j / 4.
    P = 3*np.eye(3,dtype=np.int64)-1
    def fromV(V):
        H = V @ P @ V.T
        add(4*48**2*J - 9*(48*A+H)**2)
    for T in combinations(range(k),3):
        if not all(A[i,j] for i,j in combinations(T,2)):
            continue
        U = A[:,T].copy()
        singles = np.flatnonzero(U.sum(axis=1)==1)
        V = 4*U
        choices = []
        for i in singles:
            a = int(np.argmax(U[i]))
            b,c = [b for b in range(3) if b!=a]
            if (d[T[a],i] < 2*h) != (d[T[a],T[b]] < 2*h):
                b,c = c,b
            eye = np.eye(3,dtype=np.int64)
            # -e_b is the color prescribed by the bipartition of N(T[a]).
            choices.append([t*eye[a] for t in (0,1,2,3,4)] +
                           [-t*eye[b] for t in (2,4)] + [-4*eye[c]])
        if h == 2:
            configs = product(range(8),repeat=len(singles))
        else:
            configs = [(q,)*len(singles) for q in range(8)]
        for config in configs:
            V[singles] = [opts[q] for opts,q in zip(choices,config)]
            fromV(V)
    M = np.unique(np.array(pool),axis=0).astype(np.int64)
    rng = np.random.default_rng(20261203+h)
    orders = ((p for p in permutations(range(k)) if p[0]==0 and 2*p[1]<k)
              if not samples else
              ((0,*rng.permutation(np.arange(1,k))) for _ in range(samples)))
    tri = np.triu_indices(k)
    counts = Counter()
    failures = []
    maxdepth = 0

    def certify(B, depth):
        nonlocal maxdepth
        maxdepth = max(maxdepth, depth)
        mins = B.min(axis=1)
        if mins.max() >= 0:
            return True
        # An integer conic combination of valid gap lower bounds is also
        # sufficient after dividing by the positive sum of their scales.
        scale = np.maximum(1, np.max(np.abs(B),axis=1))
        U = B/scale[:,None]
        res = linprog(np.r_[np.zeros(len(B)),-1.0],
                      A_ub=np.c_[-U.T,np.ones(B.shape[1])],
                      b_ub=np.zeros(B.shape[1]),
                      A_eq=[np.r_[np.ones(len(B)),0.0]], b_eq=[1.0],
                      bounds=[(0,None)]*len(B)+[(None,None)],method="highs")
        if res.success and res.x[-1] >= -1e-8:
            y = res.x[:-1]/scale
            y = np.rint(y*(10**9/y.max())).astype(np.int64)
            nz = y!=0
            if (y[nz].astype(object) @ B[nz].astype(object) >= 0).all():
                counts["LP_certificates"] += 1
                return True
        if depth>=5 or samples:
            return False
        # Bisect the edge whose mixed coefficient is worst for the most
        # nearly successful single kernel. Replacing a ray by its sum with
        # another ray gives two rational cones covering the parent.
        j = int(np.argmax(U.min(axis=1)))
        a,b = tri[0][np.argmin(U[j])],tri[1][np.argmin(U[j])]
        if a==b:
            off = np.flatnonzero(tri[0]!=tri[1])
            z = off[np.argmin(U[j,off])]
            a,b = tri[0][z],tri[1][z]
        S = np.empty((len(B),k,k),dtype=np.int64)
        S[:,tri[0],tri[1]]=S[:,tri[1],tri[0]]=B
        for u,v in ((a,b),(b,a)):
            H = S.copy()
            H[:,u,:] += H[:,v,:]
            H[:,:,u] += H[:,:,v]
            if not certify(H[:,tri[0],tri[1]],depth+1):
                return False
        return True

    for p in orders:
        p = list(p)
        S = M[:,p,:][:,:,p].cumsum(axis=1).cumsum(axis=2)
        B = S[:,tri[0],tri[1]]
        if B.min(axis=1).max() >= 0:
            counts["direct"] += 1
        elif certify(B,0):
            counts["additional"] += 1
        else:
            counts["open"] += 1
            if len(failures)<4: failures.append(tuple(map(int,p)))
    print("h",h,"kernels",len(M),"counts",dict(counts),"maxdepth",maxdepth,
          "open examples",failures,flush=True)

test(2,0)
test(3,240)
test(4,240)
```
