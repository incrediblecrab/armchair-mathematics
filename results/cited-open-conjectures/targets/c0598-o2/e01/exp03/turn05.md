```python
from itertools import permutations
from collections import Counter
import numpy as np

types = [0,1,2,4,10,12,16,17,20,32,33,34,68,84,96,98,160,161,256,257,258,266,272]
reps = {
    4: "287891 286891 296891 296881 286881 1b1191 4848a1 2868a1 268a1 6a28a1 b9191 233511 1a8181 108521 18a501 322501",
    5: "4a24f 6a24f 6224f 4224f 4824f 4024f 103f 1103f 12a55 13a55 55299 55289 92a55 55d67 15d67 26224f 156c3b",
}
def rel(u,v):
    return sum(1 << (3*i+j) for i in range(3) for j in range(3) if u[i]==v[j])
def transpose(t):
    return sum(1 << (3*j+i) for i in range(3) for j in range(3) if t & (1<<(3*i+j)))
def orbit_size(D):
    orbit = set()
    for p in permutations(range(3)):
        d = 0
        for h,t in enumerate(types):
            if D & (1<<h):
                z = sum(1 << (3*p[i]+p[j]) for i in range(3) for j in range(3)
                        if t & (1<<(3*i+j)))
                d |= 1<<types.index(min(z,transpose(z)))
        orbit.add(d)
    return len(orbit)

for n, masks in reps.items():
    V = list(permutations(range(n),3))
    N = len(V)
    index = {v:i for i,v in enumerate(V)}
    R = np.array([[types.index(min(rel(u,v),rel(v,u))) if u!=v else -1
                   for v in V] for u in V])
    # rho[c] takes first cop c to the fixed vertex 0 by a label permutation.
    rho = []
    for c in V:
        remaining = sorted(set(range(n)).difference(c))
        p = dict(zip(c+tuple(remaining),range(n)))
        f = np.array([index[tuple(p[x] for x in v)] for v in V])
        assert f[index[c]]==0 and len(set(f))==N
        rho.append(f)
    hist = Counter()
    for token in masks.split():
        D = int(token,16)
        B = np.ones((N,N),dtype=bool)
        distinct = R>=0
        B[distinct] = (D >> R[distinct]) & 1
        assert np.array_equal(B,B.T) and all(B.diagonal())
        neighbors = [np.flatnonzero(row) for row in B]

        def game(q):
            # Axes are cops 2,...,q, then robber; cop 1 is fixed at 0.
            shape = (N,)*q
            alive = np.broadcast_to(~B[0],shape).copy()
            for a in range(q-1):
                dims = [1]*q
                dims[a] = dims[-1] = N
                alive &= (~B).reshape(dims)
            sizes = [int(alive.sum())]
            while True:
                A = alive
                for a in reversed(range(q)):
                    X = np.moveaxis(A,a,0)
                    Y = np.empty_like(X)
                    reduce = np.any if a==q-1 else np.all
                    for i,J in enumerate(neighbors):
                        Y[i] = reduce(X[J],axis=0)
                    A = np.moveaxis(Y,0,a)
                new = alive.copy()
                for c in neighbors[0]:
                    f = rho[c]
                    new &= A[np.ix_(*([f]*q))]
                sizes.append(int(new.sum()))
                if sizes[-1]==sizes[-2]:
                    break
                alive = new
            return int(new.sum(axis=-1).min()),len(sizes)-2

        T, rounds = zip(*(game(q) for q in (1,2,3)))
        mult = orbit_size(D)
        cop = next((q for q,t in enumerate(T,1) if t==0),">3")
        hist[cop] += mult
        print(f"n={n} D={token} multiplicity={mult} T1,T2,T3={T} "
              f"strict-deletion rounds={rounds}",flush=True)
    print(f"n={n} residual mask counts by exact cop number:",dict(hist),flush=True)
```
