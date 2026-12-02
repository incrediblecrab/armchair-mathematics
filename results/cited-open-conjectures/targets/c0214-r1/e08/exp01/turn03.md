```python
from math import comb
from time import monotonic
import numpy as np

# Check subintervals of the width-16 core, so that the log-zeta reduction
# can also detect negative higher coefficients anywhere in its hook family.
lam = (16,15,14,8,6,5,3,1)
mu = (9,8,7,0,0,0,0,0)
start = monotonic()

def states(lo, hi):
    def visit(s):
        i = len(s)
        if i == len(hi):
            yield s
            return
        cap = min(hi[i], max(s[-1]-1,0)) if i else hi[0]
        for a in range(lo[i],cap+1):
            yield from visit(s+(a,))
    return list(visit(()))

def groups(S):
    idx = {s:i for i,s in enumerate(S)}
    ed = {}
    for u,s in enumerate(S):
        for i,k in enumerate(s):
            v = idx.get(s[:i]+(k+1,)+s[i+1:])
            if v is not None:
                ed.setdefault((i,k+1),[]).append((u,v))
    return [np.asarray(ed[c],dtype=np.intp).T.copy() for c in sorted(ed)]

def dot_exact(a,b):
    return sum(int(x)*int(y) for x,y in zip(a,b))

def solve(i,w):
    lo,hi = mu[i:],lam[i:]
    A = states(lo,(w-1,)+hi[1:])
    B = states((w,)+lo[1:],(w,)+hi[1:])
    ga,gb = groups(A),groups(B)
    na,nb = len(A),len(B)
    aa,bb = np.array(A,dtype=np.int8),np.array(B,dtype=np.int8)
    X = np.ones((na,nb),dtype=bool)
    for k in range(1,len(lo)):
        X &= aa[:,k,None]<=bb[None,:,k]
    nx = int(X.sum())
    pred,succ = np.ones(na,dtype=np.int64),np.ones(nb,dtype=np.int64)
    for u,v in ga:
        pred[v] += pred[u]
    for u,v in reversed(gb):
        succ[u] += succ[v]

    # Degree-D homogeneous certificate: Z_A C_j + C_{j-1} Z_B
    # = binom(D+1,j) X, with C_{-1}=C_{D+1}=0.  Nonnegative coefficients
    # C_j multiply x^j(1-x)^(D-j).  The final zero checks the degree bound.
    D = 2*w-2
    T = np.zeros(X.shape,dtype=np.uint32)
    seen = np.zeros((na,(nb+7)//8),dtype=np.uint8)
    right_mass = 0
    peak = 0
    anchor = None
    if i==0 and w==16:
        anchor = (A.index(mu),B.index(lam))
        anchor_coeffs = []
    for j in range(D+2):
        c = comb(D+1,j)
        assert c < 2**32
        if j:
            for a in range(0,na,96):
                tile = T[a:a+96].T.copy(order="C")
                for u,v in gb:
                    tile[v] += tile[u]
                T[a:a+96] = tile.T
        np.negative(T,out=T)
        np.add(T,np.uint32(c),where=X,out=T)
        for us,vs in ga:
            for u,v in zip(us,vs):
                np.subtract(T[u],T[v],out=T[u])

        # Treat residues as nonnegative candidate integers. Each residual in
        # Z_A T + C_{j-1} Z_B - cX is a multiple of 2^32 and is >= -c,
        # hence is nonnegative. Exact zero total proves every entry is zero.
        left_mass = dot_exact(pred,T.sum(axis=1,dtype=np.uint64))
        if left_mass + right_mass != c*nx:
            print("certificate failed at",i,w,j,"mass excess",
                  left_mass+right_mass-c*nx,flush=True)
            return False
        right_mass = dot_exact(succ,T.sum(axis=0,dtype=np.uint64))
        if j==D+1:
            assert not np.any(T)
        else:
            peak = max(peak,int(T.max()))
            for a in range(0,na,128):
                seen[a:a+128] |= np.packbits(T[a:a+128]!=0,axis=1)
            if anchor:
                anchor_coeffs.append(int(T[anchor]))
    if anchor:
        def choose(n,k):
            return comb(n,k) if 0<=k<=n else 0
        assert anchor_coeffs == [
            sum(b*choose(D-21,j-k) for k,b in ((12,50),(13,12),(14,2)))
            for j in range(D+1)]
    nonzero = int(np.unpackbits(seen).sum())
    print("leading rows removed",i,"new top width",w,"states",na,nb,
          "comparable",nx,"strictly positive kernels",nonzero,
          "max elevated coefficient",peak,"elapsed",round(monotonic()-start,1),
          flush=True)
    return True

# If the first i rows of both endpoints agree they can be deleted.
# Widths <=10 were already certified. All wider subintervals occur below.
todo = [(i,w) for i in (2,1,0) for w in range(11,lam[i]+1)]
for z,(i,w) in enumerate(todo):
    if monotonic()-start>228:
        print("remaining",todo[z:],flush=True)
        break
    if not solve(i,w):
        break
else:
    print("All wider marked subintervals of the seam core certified.",flush=True)
```
