```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
import numpy as np

# First check the interval characters against coefficient-free Ptolemy expansions.
T = [(0,2),(2,9),(3,9),(3,8),(4,8),(4,7),(5,7)]
zero = (0,)*7
def cross(a,b,c,d):
    return a<c<b<d or c<a<d<b

@lru_cache(None)
def diagonal(a,b):
    if b-a in (1,9):
        return {zero:1}
    if (a,b) in T:
        j = T.index((a,b))
        return {tuple(int(i==j) for i in range(7)):1}
    j = next(i for i,(c,d) in enumerate(T) if cross(a,b,c,d))
    c,d = T[j]
    out = Counter()
    for u,v in ((c,d),(d,c)):
        for p,m in diagonal(*sorted((a,u))).items():
            for r,n in diagonal(*sorted((b,v))).items():
                key = tuple(p[i]+r[i]-(i==j) for i in range(7))
                out[key] += m*n
    return dict(out)

arrows = [(i,j) for i in (0,2,4,6) for j in (i-1,i+1) if 0<=j<7]
for lo,hi,arc in ((1,7,(1,6)),(1,5,(1,7)),(3,7,(2,6)),
                  (2,5,(0,7)),(3,6,(2,5))):
    d = tuple(int(lo<=i<=hi) for i in range(1,8))
    P = Counter()
    for e in product(*(range(v+1) for v in d)):
        if any(e[i]>e[j] for i,j in arrows if d[j]):
            continue
        alpha = list(-v for v in d)
        for i,j in arrows:
            alpha[i] += d[j]-e[j]
            alpha[j] += e[i]
        P[tuple(alpha)] += 1
    assert P == diagonal(*arc)
    print("Ptolemy verified", (lo,hi), arc, "sum of coefficients", sum(P.values()))

@lru_cache(maxsize=384)
def arm(g,a,b,f,l,r):
    H = f+l+r
    outer = a+b if g==1 else a
    A = np.zeros((H+1,a+b+1,outer+H+1),np.int64)
    for i,j,k,m in product(range(f+1),range(l+1),range(a-f+1),range(b-l+1)):
        s = i+j+k+m
        w = comb(f,i)*comb(l,j)*comb(a-f,k)*comb(b-l,m)
        D = s if g==1 else i+k
        Z = i+j+r
        choices = np.array([w*comb(D,v) for v in range(D+1)],np.int64)
        for t in range(Z+1):
            A[t,s,t:t+D+1] += comb(Z,t)*choices
    return A

def mixture(g,a,b,c,H):
    assert 34**a*(13 if g==1 else 8)**(b+c)<2**63
    C = None
    for f in range(min(H,a)+1):
        for l in range(max(0,H-f-c),min(b,H-f)+1):
            r = H-f-l
            L = arm(g,a,b,f,l,r)
            R = arm(g,a,c,f,r,l)
            if C is None:
                C = np.zeros((2*H+1,*L.shape[1:],*R.shape[1:]),np.int64)
            L = L*(comb(a,f)*comb(b,l)*comb(c,r))
            for i,j in product(range(H+1),repeat=2):
                C[i+j] += L[i,:,:,None,None]*R[j,None,None,:,:]
    return C

def test():
    # Complete the missing layers of the previous degree <=9 search.
    for H in (0,3,4,5,6,7,8,9):
        cases = 0
        counts = {j:[0,0,0] for j in (2,4,6)}
        for n in range(max(1,H),10):
            for a in range(n+1):
                for c in range((n-a)//2+1):
                    b = n-a-c
                    for g in (1,2):
                        C = mixture(g,a,b,c,H)
                        cases += 1
                        for axis,j in ((0,4),(2,2),(4,6)):
                            Y = np.moveaxis(C,axis,-1)
                            support = Y>0
                            counts[j][0] += int(support.any(axis=-1).sum())
                            gaps = (np.maximum.accumulate(support,axis=-1) &
                                    np.maximum.accumulate(support[...,::-1],axis=-1)[...,::-1] &
                                    ~support)
                            if gaps.any():
                                pos = tuple(map(int,np.argwhere(gaps)[0]))
                                print("INTERNAL ZERO",g,(a,b,c),H,j,pos,Y[pos[:-1]].tolist())
                                return
                            x,y,z = Y[...,:-2],Y[...,1:-1],Y[...,2:]
                            eligible = (x>0)&(z>0)
                            if not eligible.any():
                                continue
                            x,y,z = x[eligible],y[eligible],z[eligible]
                            if max(x.max(),y.max(),z.max())>3037000499:
                                x,y,z = x.astype(object),y.astype(object),z.astype(object)
                            D = y*y-x*z
                            counts[j][1] += len(D)
                            counts[j][2] += int((D==0).sum())
                            if (D<0).any():
                                idx = np.flatnonzero(D<0)[0]
                                pos = tuple(map(int,np.argwhere(eligible)[idx]))
                                print("NEGATIVE DETERMINANT",g,(a,b,c),H,j,
                                      "other indices",pos[:-1],"center",pos[-1]+1,
                                      "slice",Y[pos[:-1]].tolist(),"D",D[idx])
                                return
        print("H",H,"cases",cases,"by direction [nonempty slices, interior triples, equalities]",
              counts,flush=True)
test()
```
