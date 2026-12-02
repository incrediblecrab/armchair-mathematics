```python
from itertools import combinations, product
from fractions import Fraction
from random import Random
import numpy as np
from scipy.sparse import csr_matrix

def geometry(q):
    def times(a,b):
        if q == 3:
            return a*b % 3
        v = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
        return v ^ (7 if v & 4 else 0)  # GF(4) = GF(2)[z]/(z²+z+1)
    mul = np.array([[times(a,b) for b in range(q)] for a in range(q)])
    add = np.array([[(a+b) % 3 if q == 3 else a^b for b in range(q)]
                    for a in range(q)])
    pts = [tuple([0]*i+[1]+list(t)) for i in range(5)
           for t in product(range(q), repeat=4-i)]
    index = {x:i for i,x in enumerate(pts)}
    n = len(pts)
    P = np.array(pts)
    perp = np.zeros((n,n),dtype=np.int8)
    for col in P.T:
        perp = add[perp,mul[col[:,None],col[None,:]]]
    perp = perp == 0
    lines, bases = [], []
    for i,j in combinations(range(5),2):
        free = [(r,c) for r,p in enumerate((i,j))
                for c in range(p+1,5) if c != j]
        for values in product(range(q),repeat=len(free)):
            R = np.zeros((2,5),dtype=int)
            R[0,i] = R[1,j] = 1
            for rc,v in zip(free,values):
                R[rc] = v
            u,v = R
            bases.append((index[tuple(u)],index[tuple(v)]))
            lines.append([index[tuple(add[u,mul[c,v]])] for c in range(q)]
                         + [index[tuple(v)]])
    L = np.array(lines)
    i,j = np.array(bases).T
    planes = perp[i] & perp[j]  # plane indexed by its perpendicular line
    nl = len(L)
    E = {(1,2):csr_matrix((np.ones(L.size,dtype=np.int64),
                            (np.repeat(np.arange(nl),q+1),L.ravel())),
                           shape=(nl,n)),
         (1,3):csr_matrix(planes,dtype=np.int64),
         (1,4):csr_matrix(perp,dtype=np.int64)}
    rr,cc = [],[]
    for start in range(0,nl,64):
        block = planes[start:start+64]
        r,c = np.nonzero(block[:,i] & block[:,j])
        rr.append(start+r)
        cc.append(c)
    E[2,3] = csr_matrix((np.ones(sum(map(len,rr)),dtype=np.int64),
                          (np.concatenate(rr),np.concatenate(cc))),
                         shape=(nl,nl))
    E[3,4] = E[1,2].T.tocsr()
    E[2,4] = E[1,3].T.tocsr()
    assert np.all(E[2,3].getnnz(axis=1) == q*q+q+1)
    assert (E[2,3] != E[2,3].T).nnz == 0
    return pts,E

def experiment(q):
    pts,E = geometry(q)
    Et = {ij:M.T.tocsr() for ij,M in E.items()}
    J = [i for i,p in enumerate(pts) if p[0] == 0]
    K = [i for i,p in enumerate(pts) if p[0] != 0]
    h,k,n = len(J),len(K),len(pts)

    def evaluate(X,check):
        e = {1:X}
        pointcounts = E[1,2] @ X
        # A subspace is spanned iff two distinct ambient hyperplanes of
        # that subspace are spanned. Always use ambient dimensions here.
        for r in (2,3,4):
            counts = pointcounts if r == 2 else E[r-1,r] @ e[r-1]
            e[r] = (counts >= 2).astype(np.int64)
        span = e[4].sum(axis=0) >= 2
        lo,hi = {},{}
        for j in range(1,5):
            lo[j] = (-1-sum(E[i,j] @ lo[i] for i in range(1,j))) * e[j]
        for i in range(4,0,-1):
            hi[i] = (-1-sum(Et[i,j] @ hi[j] for j in range(i+1,5))) * e[i]
        A = 1+sum(M.sum(axis=0) for M in lo.values())  # -mu(0,top)
        W1,W2,W3 = [-(lo[i]*hi[i]).sum(axis=0) for i in (1,2,3)]
        mid = E[2,3] @ (pointcounts*e[2]) - E[1,3] @ X
        W13 = (mid*hi[3]).sum(axis=0)
        B,C = W1+W2+W3-3*A,W13-W1-W3+A
        if check:
            # Independent inversion at three integers. With U_d=(-x)^d,
            # V_d=(-1)^d, the reduced dual kernel is -U^{-1}D,
            # D=(xU-V)/(x-1); hence D H*=U, also at x=1.
            for x,expected in [(0,A),(-1,C),(1,16*A+4*B+C)]:
                d = [(-1)**g*sum(x**i for i in range(g+1)) for g in range(6)]
                top = {}
                for i in range(4,0,-1):
                    top[i] = e[i]*((-x)**(5-i)-d[5-i]-
                                sum(d[j-i]*(Et[i,j] @ top[j])
                                    for j in range(i+1,5)))
                value = (-x)**5-d[5]-sum(d[i]*M.sum(axis=0) for i,M in top.items())
                assert np.array_equal(value[span],expected[span])
        return np.stack((A,B,C,W1,W2,W3,W13),axis=1)*span[:,None]

    if q == 3:
        strata = [(0,81,1),(0,80,4),(0,79,8),(0,78,256),(0,75,256),
                  (1,80,8),(1,79,128),(1,78,256),(2,76,256),
                  (0,68,256),(3,70,128),(8,76,128),
                  (40,81,1),(39,81,4),(40,80,4),(39,80,8),
                  (39,79,128),(38,80,128),(38,78,128),(36,74,128)]
    else:
        strata = [(0,228,768),(0,229,384),(0,227,384),(0,224,256),
                  (0,232,256),(1,228,384),(1,227,256),(1,229,256),
                  (2,224,128),(4,232,128),(0,208,128),(0,248,128),
                  (85,256,1),(84,256,4),(85,255,4),(84,255,8),
                  (83,255,128),(84,254,128),(82,253,128),(78,248,128)]
    best = [None,None]
    failures = [0,0]
    total = 0
    for a,b,reps in strata:
        mins = [None,None]
        for start in range(0,reps,16):
            m = min(16,reps-start)
            X = np.zeros((n,m),dtype=np.int64)
            for t in range(m):
                rng = Random((((q*100+a)*300+b)*10000+start+t))
                for pool,s in ((J,a),(K,b)):
                    if s <= len(pool)//2:
                        X[rng.sample(pool,s),t] = 1
                    else:
                        X[pool,t] = 1
                        X[rng.sample(pool,len(pool)-s),t] = 0
            values = evaluate(X,start == 0)
            for t,row in enumerate(values):
                A,B,C,W1,W2,W3,W13 = map(int,row)
                if A == 0:
                    continue
                total += 1
                ratios = (Fraction(B*B,4*A*C),Fraction(W1*W3,A*W13))
                for z,ratio in enumerate(ratios):
                    failures[z] += ratio < 1
                    if mins[z] is None or ratio < mins[z]:
                        mins[z] = ratio
                    if best[z] is None or ratio < best[z][0]:
                        best[z] = (ratio,(a,b,start+t),(A,B,C,W1,W2,W3,W13),
                                   B*B-4*A*C,W1*W3-A*W13,
                                   [int(p) for p in (J if a <= h//2 else J)
                                    if X[p,t] == int(a <= h//2)],
                                   [int(p) for p in K if X[p,t] == int(b <= k//2)])
                if min(ratios) < 1:
                    print("FAILURE",q,a,b,start+t,ratios,list(map(int,row)),
                          "retained",np.flatnonzero(X[:,t]).tolist(),flush=True)
        print("sample",q,a,b,reps,"min ratios",*[str(v) for v in mins],flush=True)
    print("TOTAL",q,total,"failures (disc,flag)",failures,flush=True)
    for label,record in zip(("disc","flag"),best):
        print("BEST",q,label,record,flush=True)

for q in (3,4):
    experiment(q)
```
