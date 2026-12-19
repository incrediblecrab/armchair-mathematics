```python
from itertools import product
import numpy as np

# Test an induction for the tube: peel off two palette colors, giving each
# vertex exactly one of them. A lens parameter drops by one iff its ends
# receive the same new color. Test the residual cap's odd girth exactly.
def run(k, anti, prev):
    h = 2*k+3
    states = [(p,q) for p,q in product(range(k+1),repeat=2) if k<=p+q<=k+1] if anti else [(p,) for p in range(k+1)]
    rings = np.array(list(product(range(k+1),repeat=4)),dtype=np.int16)
    powers = (k+1)**np.arange(3,-1,-1)
    sym = []
    for s,t in product((1,-1),range(4)):
        ix = [(s*i+t)%4 for i in range(4)]
        ex = [(s*i+t-(s==-1))%4 for i in range(4)]
        inv = np.argsort(rings[:,ex]@powers)
        sym.append((s,ix,inv))
    peels = []
    for b in product(range(2),repeat=4):
        ds = [tuple(int(b[i]==((i+j)%2)) for j in range(1+anti)) for i in range(4)]
        dr = [int(b[i]==b[(i+1)%4]) for i in range(4)]
        rr = rings-dr
        valid = ((rr>=0)&(rr<k)).all(axis=1)
        peels.append((ds,valid,np.clip(rr,0,k-1)@(k**np.arange(3,-1,-1))))
    def edge(D,u,v,length,par):
        for s in (0,1):
            a,c = 2*u+s,2*v+(s^par)
            D[...,a,c] = D[...,c,a] = np.minimum(D[...,a,c],length)
    def close(D):
        for j in range(D.shape[-1]):
            np.minimum(D,D[...,j,None]+D[...,None,j,:],out=D)
    def admissible(L):
        D = np.full((16,16),h,np.uint8)
        np.fill_diagonal(D,0)
        for i in range(4):
            edge(D,i,(i+1)%4,1,1)
            for j,p in enumerate(L[i]):
                edge(D,(i+j)%4,4+i,2*p+1,1)
                edge(D,(i+j)%4,4+i,2*(k+1-p),0)
        close(D)
        if np.any(D[np.arange(0,16,2),np.arange(1,16,2)]<h):
            return np.zeros(len(rings),bool)
        # Eliminate the inner ring after computing its exact distances.
        E = np.broadcast_to(D[8:,8:],(len(rings),8,8)).copy()
        for i in range(4):
            edge(E,i,(i+1)%4,2*rings[:,i]+1,1)
            edge(E,i,(i+1)%4,2*(k+1-rings[:,i]),0)
        close(E)
        return (E[:,np.arange(0,8,2),np.arange(1,8,2)]==h).all(axis=1)

    table,good,miss,reps = {},0,0,[]
    for L in product(states,repeat=4):
        if L in table: continue
        row = admissible(L)
        left = row.copy()
        if prev is not None:
            for ds,valid,idx in peels:
                K = tuple(tuple(a-b for a,b in zip(u,v)) for u,v in zip(L,ds))
                if K in prev:
                    left &= ~(valid&prev[K][idx])
                    if not left.any(): break
        if prev is not None and left.any() and len(reps)<3:
            reps.append((L,tuple(map(int,rings[np.flatnonzero(left)[0]]))))
        for s,ix,inv in sym:
            K = tuple(L[i][::-1] if s<0 else L[i] for i in ix)
            if K not in table:
                table[K] = row[inv]
                good += int(row.sum())
                if prev is not None: miss += int(left.sum())
    print("k",k,"links",4*(1+anti),"admissible caps",good,
          "no admissible one-pair peel",miss if prev is not None else "base",
          "examples (B_i link tuples, outer rim p)",reps,flush=True)
    return table

for anti in (False,True):
    prev = None
    for k in range(2,7):
        prev = run(k,anti,prev)
```
