```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import itertools, math
from collections import Counter
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Inverse search: optimize BOTH branch truth tables, rather than choosing
# majority gates first. A and B use overlapping coordinate sets; their
# selector is a parity meeting both exclusive parts. All axes have weight 1.
# For fixed geometry, permuting coordinates within the six cells preserves
# every constraint and the objective. Orbit averaging gives an LP upper bound;
# orbit-constant Boolean solutions, if found, are checked on the actual cube.

@lru_cache(None)
def transform(q):
    return np.array([
        [sum((-1)**i * math.comb(h,i) * math.comb(q-h,t-i)
             for i in range(max(0,t-q+h), min(h,t)+1))
         for t in range(q+1)] for h in range(q+1)], dtype=np.int64)

def instance(a,b,r,ua,ub,uc):
    # Cell record = (size, visible to A, visible to B, in selector).
    cells=[z for z in [(ua,1,0,1),(a-r-ua,1,0,0),
                        (ub,0,1,1),(b-r-ub,0,1,0),
                        (uc,1,1,1),(r-uc,1,1,0)] if z[0]]
    dims=tuple(z[0]+1 for z in cells)
    n=a+b-r
    N=1<<n
    levels=np.indices(dims,dtype=np.int16).reshape(len(dims),-1)
    deg=levels.sum(axis=0)
    rev=tuple(slice(None,None,-1) if z[3] else slice(None) for z in cells)
    rows=[]
    for side in (1,2):
        K=np.ones((1,1),dtype=np.int64)
        arity=0
        for z in cells:
            q=z[0]
            if z[side]:
                block=transform(q)
                arity+=q
            else:
                block=np.zeros((q+1,1),dtype=np.int64)
                block[0,0]=1
            K=np.kron(K,block)
        K*=N>>arity
        shifted=K.reshape(dims+(-1,))[rev].reshape(K.shape)
        rows.append((K,shifted))
    # M maps branch orbit values to 2N times each Walsh coefficient.
    # The term shifted by the selector is added on one side and subtracted
    # on the other. Thus cancellations at common masks are fully allowed.
    sizes=np.array([z[0] for z in cells],dtype=np.int64)
    mult=sizes@levels[:,deg==1]
    return n,N,cells,rows,deg,mult

def check_truth(n,cells,pol,y,D):
    N=1<<n
    masks=[]
    start=0
    for q,*_ in cells:
        masks.append(((1<<q)-1)<<start)
        start+=q
    sel=sum(m for m,z in zip(masks,cells) if z[3])
    sizes=[math.prod(z[0]+1 for z in cells if z[t]) for t in (1,2)]
    values=np.where(y>=0,1,-1)
    truth=[]
    for x in range(N):
        side=1 if (1-2*((sel&x).bit_count()%2))==pol else 2
        j=0
        for z,m in zip(cells,masks):
            if z[side]:
                j=j*(z[0]+1)+(x&m).bit_count()
        truth.append(int(values[(sizes[0] if side==2 else 0)+j]))
    v=np.array(truth,dtype=np.int64)
    for i in range(n):
        U=v.reshape(-1,2<<i)
        l,h=U[:,:1<<i].copy(),U[:,1<<i:].copy()
        U[:,:1<<i],U[:,1<<i:]=l+h,l-h
    actual=max(int(s).bit_count() for s in np.flatnonzero(v))
    g=sum(int(v[1<<i]) for i in range(n))
    if actual<=D and g>0 and g*g>N*N*actual:
        print("EXACT HIT", dict(n=n,selector=sel,polarity=pol,cells=cells,
              translation=0,basis=[1<<i for i in range(n)],gain=(g,N),
              actual_degree=actual,comparison=(g*g,N*N*actual)),
              "negative truth table bitset",hex(sum(1<<i for i,x in enumerate(truth) if x<0)))
        return True
    return False

def run():
    totals=Counter()
    left=Counter()
    examples=[]
    for a,b in [(3,7),(5,5),(5,7),(7,7)]:
        counts=Counter()
        for r in range(1,a):
            n=a+b-r
            if not 8<=n<=12: continue
            for ua,ub,uc in itertools.product(range(1,a-r+1),range(1,b-r+1),range(r+1)):
                n,N,cells,rows,deg,mult=instance(a,b,r,ua,ub,uc)
                for pol in (1,-1):
                    counts['geometries']+=1
                    M=np.hstack((rows[0][0]+pol*rows[0][1],
                                 rows[1][0]-pol*rows[1][1]))
                    c=mult@M[deg==1]
                    l1=sum(abs(int(z)) for z in c)
                    for D in range(3,8):
                        # Boolean degree <=D gives singleton coefficients in
                        # 2^(1-D) Z: in the {0,1}-monomial expansion every
                        # nonconstant coefficient is an even integer.
                        step=1<<(D-1)
                        need=math.isqrt(D*step*step)+1
                        if l1*step < 2*N*need:
                            counts['objective cap']+=1
                            continue
                        A=M[(deg>D)&np.any(M!=0,axis=1)]
                        res=linprog(-c.astype(float), A_eq=csr_matrix(A),
                                    b_eq=np.zeros(len(A)),bounds=(-1,1),method='highs')
                        if not res.success: raise RuntimeError(res.message)
                        # For every real dual vector z, gain <= ||c-A^T z||_1/(2N).
                        # Only an exact integer check is counted as a dual exclusion.
                        dual=-res.eqlin.marginals
                        cert=False
                        if -res.fun*step < 2*N*need-1e-6:
                            for den in (1<<16,1<<28):
                                z=[round(float(t)*den) for t in dual]
                                remainder=[int(t)*den for t in c]
                                for j in np.flatnonzero(z):
                                    for h in np.flatnonzero(A[j]):
                                        remainder[h]-=z[j]*int(A[j,h])
                                if step*sum(map(abs,remainder)) < 2*N*need*den:
                                    cert=True
                                    break
                        if cert:
                            counts['integer dual cap']+=1
                        else:
                            counts['unresolved LP']+=1
                            left[(a,b,D)]+=1
                            examples.append((-res.fun/(2*N)-need/step,
                                             (a,b,r,ua,ub,uc,pol,D),-res.fun/(2*N)))
                            if check_truth(n,cells,pol,res.x,D): return
        totals.update(counts)
        print((a,b),dict(counts),flush=True)
    print("Totals:",dict(totals))
    print("Unresolved by branch arities and cost:",sorted(left.items()))
    print("Largest relaxed excesses over first admissible Boolean gain:",
          sorted(examples,reverse=True)[:12])
run()
```
