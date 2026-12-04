```python
from itertools import product, combinations
from collections import Counter
import numpy as np

# Resolve the nonpeelable tube caps by exact coloring, not by treating
# failure of the sufficient peeling test as failure of fractional coloring.
def classify(k, anti, prev):
    h = 2*k+3
    states = ([(p,q) for p,q in product(range(k+1),repeat=2) if k<=p+q<=k+1]
              if anti else [(p,) for p in range(k+1)])
    rings = np.array(list(product(range(k+1),repeat=4)),dtype=np.int16)
    powers = (k+1)**np.arange(3,-1,-1)
    sym = []
    for s,t in product((1,-1), range(4)):
        ix = [(s*i+t)%4 for i in range(4)]
        ex = [(s*i+t-int(s==-1))%4 for i in range(4)]
        sym.append((s,ix,np.argsort(rings[:,ex]@powers)))
    peels = []
    for b in product(range(2),repeat=4):
        ds = [tuple(int(b[i]==((i+j)%2)) for j in range(len(states[0]))) for i in range(4)]
        rr = rings-[int(b[i]==b[(i+1)%4]) for i in range(4)]
        peels.append((ds,((rr>=0)&(rr<k)).all(axis=1),
                      np.clip(rr,0,k-1)@(k**np.arange(3,-1,-1))))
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
        E = np.broadcast_to(D[8:,8:],(len(rings),8,8)).copy()
        for i in range(4):
            edge(E,i,(i+1)%4,2*rings[:,i]+1,1)
            edge(E,i,(i+1)%4,2*(k+1-rings[:,i]),0)
        close(E)
        return (E[:,np.arange(0,8,2),np.arange(1,8,2)]==h).all(axis=1)

    sets = [sum(1<<j for j in c) for c in combinations(range(2*k+1),k)]
    idx = {s:i for i,s in enumerate(sets)}
    allsets = (1<<len(sets))-1
    N = [[sum(1<<i for i,t in enumerate(sets) if p-1<=(s&t).bit_count()<=p)
          for s in sets] for p in range(k+1)]
    X,Y,S = (1<<k)-1,((1<<k)-1)<<k,1<<(2*k)
    traces = [(X,Y,X,Y),(X,Y,(X^1)|S,Y),(X,Y,X,(Y^(1<<k))|S)]
    def bits(x):
        while x:
            t = x&-x
            yield t.bit_length()-1
            x ^= t
    def domains(A,L):
        out = []
        for i in range(4):
            d = allsets
            for j,p in enumerate(L[i]):
                d &= N[p][idx[A[(i+j)%4]]]
            out.append(d)
        return out
    def witness(A,D,L,r):
        for a in bits(D[0]):
            left,right = D[1]&N[r[0]][a],D[3]&N[r[3]][a]
            if not left or not right: continue
            for c in bits(D[2]):
                b,d = left&N[r[1]][c],right&N[r[2]][c]
                if not b or not d: continue
                B = tuple(sets[i] for i in (a,next(bits(b)),c,next(bits(d))))
                # Check the returned masks directly against all endpoint conditions.
                assert all(not (A[i]&A[(i+1)%4]) for i in range(4))
                assert all(r[i]-1<=(B[i]&B[(i+1)%4]).bit_count()<=r[i] for i in range(4))
                assert all(p-1<=(B[i]&A[(i+j)%4]).bit_count()<=p
                           for i in range(4) for j,p in enumerate(L[i]))
                return B
        return None

    table, hist, sample = {},Counter(),None
    for L in product(states,repeat=4):
        if L in table: continue
        row = admissible(L)
        left = row.copy()
        if prev is not None:
            for ds,valid,idx0 in peels:
                K = tuple(tuple(a-b for a,b in zip(u,v)) for u,v in zip(L,ds))
                if K in prev: left &= ~(valid&prev[K][idx0])
                if not left.any(): break
        orbit = 0
        for s,ix,inv in sym:
            K = tuple(L[i][::-1] if s<0 else L[i] for i in ix)
            if K not in table:
                table[K] = row[inv]
                orbit += 1
        if prev is None: continue
        if left.any():
            Ds = [domains(A,L) for A in traces]
            for i in np.flatnonzero(left):
                r = tuple(map(int,rings[i]))
                cert = [witness(A,D,L,r) for A,D in zip(traces,Ds)]
                mask = sum(1<<j for j,B in enumerate(cert) if B is not None)
                hist[mask] += orbit
                if sample is None or mask!=7:
                    sample = (L,r,mask,cert)
    print("k",k,"links",4*(1+anti),"admissible",sum(int(x.sum()) for x in table.values()),
          "projection masks among no-peel exceptions",dict(hist),
          "example (links, rim, mask, outer-set bitmasks per canonical trace)",sample,flush=True)
    return table

for anti in (False,True):
    prev = None
    for k in (2,3,4):
        prev = classify(k,anti,prev)
```
