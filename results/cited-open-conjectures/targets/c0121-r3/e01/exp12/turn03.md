```python
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb
from time import monotonic
import numpy as np

@lru_cache(None)
def bins(n):
    return np.array([comb(n,i) for i in range(n+1)], dtype=object)

def base(a,l,r):
    # Remove [3,4]^b. Store coefficients by sink-4 count c0 and
    # (e1-e5+a+1, e5+e7, e3+e5). Adding that power only changes the last index.
    out = [defaultdict(int) for _ in range(a+2)]
    for s2,s4 in product(range(2),repeat=2):
        ll = l-s2
        if not 0 <= ll <= a: continue
        for cc in range(a+1):
            c0 = cc+s4
            for i,j in product(range(min(ll,cc)+1),range(min(r,cc)+1)):
                k = (comb(a,cc)*comb(cc,i)*comb(a-i,ll-i)
                     *comb(cc,j)*comb(a-j,r-j))
                for p,q in product(range(s2*s4+1),range(s4+1)):
                    e3,e5 = i+p,j+q
                    for e1,e7 in product(range(ll+1),range(r+1)):
                        out[c0][e1-e5+a+1,e5+e7,e3+e5] += (
                            k*comb(ll,e1)*comb(r,e7))
    sparse = []
    for c0,T in enumerate(out):
        groups = defaultdict(list)
        for (di,w,v),coef in T.items():
            groups[v].append((di*(2*a+2)+w,coef))
        sparse.append([(v,np.array([i for i,k in entries]),
                        np.array([k for i,k in entries],dtype=object)[:,None])
                       for v,entries in groups.items()])
    return sparse

def search(a,b):
    D = 2*a+2
    mass = slices = triples = 0
    best = None
    d = (a,a+1,a+b+1,a+b+1,a+1,a,a)
    for l,r in product(range(a+2),range(a+1)):
        small = base(a,l,r)
        for c in range(a+b+2):
            V = c+a+2
            flat = np.zeros((D*D,V),dtype=object)
            for c0 in range(max(0,c-b),min(a+1,c)+1):
                h = c-c0
                ker = comb(b,h)*bins(h)
                for v,idx,coef in small[c0]:
                    flat[idx,v:v+h+1] += coef*ker
            mass += flat.sum()
            f = flat.reshape(D,D,V)
            # At fixed u=e1+e3, increasing v=e3+e5 decreases e1-e5.
            shifted = np.zeros((D,D,V+D-1),dtype=object)
            for di in range(D):
                shifted[di,:,di:di+V] = f[di]
            planes = (f.transpose(1,2,0),shifted.transpose(1,2,0)[:,:,::-1],
                      f.transpose(0,2,1))
            for j,P in enumerate(planes):
                nz = P!=0
                starts = nz[...,0].astype(int)+np.count_nonzero(
                    (~nz[...,:-1]) & nz[...,1:],axis=-1)
                slices += int(np.count_nonzero(starts))
                valid = nz[...,:-2] & nz[...,2:]
                triples += int(valid.sum())
                gap = starts>1
                A,B,C = P[...,:-2][valid],P[...,1:-1][valid],P[...,2:][valid]
                den = A*C
                num = B*B
                bad = num<den
                if gap.any() or bad.any():
                    if gap.any():
                        i,k = map(int,np.argwhere(gap)[0])
                    else:
                        t = int(np.flatnonzero(bad)[0])
                        i,k,_ = (int(x[t]) for x in np.nonzero(valid))
                    if j==0:
                        u0,other = k-a-1,(k,i)
                    elif j==1:
                        u0,other = k-D+1,(k-a-1,i)
                    else:
                        u0,other = 0,(i-a-1+k,k)
                    print("FAIL nested",a,b,"d",d,"sinks",(l,c,r),
                          "direction",2*j+2,"fixed other source-pair sums",other,
                          "first Laurent q",u0-d[2*j+1],"row",P[i,k].tolist(),flush=True)
                    return False
                if len(num):
                    score = int(np.min((1000*num)//den))
                    best = score if best is None else min(score,best)
    assert mass == 34**a*8*3**b, (mass,34**a*8*3**b)
    if (a,b)==(2,2):
        assert (slices,triples,best)==(3002,2157,2860)
    print("nested exhaustive",a,b,"nonzero slices",slices,"interior triples",triples,
          "min floor(1000 B²/AC)",best,flush=True)
    return True

start = monotonic()
for a,b in [(2,2),(1,192),(2,96),(3,48),(4,24),(5,16),(6,12),(7,8)]:
    if monotonic()-start>200: break
    if not search(a,b): break
```
