```python
from functools import lru_cache
from math import comb
from fractions import Fraction
from itertools import product
import numpy as np

# a,b,c = powers of full, left-short, right-short intervals.
# f,l,r = numbers of their copies with vertex 4 selected.
@lru_cache(maxsize=256)
def arm(family, a, b, c, f, l, r):
    H = f+l+r
    outer = a+b if family == 1 else a
    A = np.zeros((H+1, a+b+1, outer+H+1), dtype=np.int64)
    for i, j, k, m in product(range(f+1), range(l+1),
                              range(a-f+1), range(b-l+1)):
        # Selected outer sinks among active full, active short,
        # inactive full, inactive short copies, respectively.
        s = i+j+k+m
        w = comb(f,i)*comb(l,j)*comb(a-f,k)*comb(b-l,m)
        D = s if family == 1 else i+k  # available vertex-1 choices
        Z = i+j+r                     # available vertex-3 choices
        for t in range(Z+1):
            wt = w*comb(Z,t)
            for v in range(D+1):
                A[t,s,v+t] += wt*comb(D,v)
    return A

def mixture(family, a, b, c, H):
    assert 34**a * (13 if family == 1 else 8)**(b+c) < 2**63
    C = None
    for f in range(min(H,a)+1):
        for l in range(max(0,H-f-c),min(b,H-f)+1):
            r = H-f-l
            L = arm(family,a,b,c,f,l,r)
            R = arm(family,a,c,b,f,r,l)
            if C is None:
                C = np.zeros((2*H+1,*L.shape[1:],*R.shape[1:]), dtype=np.int64)
            w = comb(a,f)*comb(b,l)*comb(c,r)
            for i,j in product(range(H+1), repeat=2):
                C[i+j] += (w*L[i,:,:,None,None])*R[j,None,None,:,:]
    return C  # axes: q,e2,K,e6,R

def scan():
    for H in (1,2):
        tested = 0
        counts = {j:[0,0,0] for j in (2,4,6)}
        best = {}
        for n in range(H,10):
            for a in range(n+1):
                for c in range((n-a)//2+1):
                    b = n-a-c  # b >= c by reflection
                    for family in (1,2):
                        C = mixture(family,a,b,c,H)
                        tested += 1
                        for axis,j in ((0,4),(2,2),(4,6)):
                            Y = np.moveaxis(C,axis,-1)
                            delta = np.diff(Y,axis=-1)
                            nonuni = (np.maximum.accumulate(delta<0,axis=-1) & (delta>0)).any(axis=-1)
                            counts[j][0] += int((Y.max(axis=-1)>0).sum())
                            if nonuni.any():
                                pos = tuple(np.argwhere(nonuni)[0])
                                print("UNIMODALITY FAIL: family,powers,H,direction,remaining indices,slice",
                                      family,(a,b,c),H,j,pos,Y[pos].tolist())
                                return
                            if Y.shape[-1] < 3:
                                continue
                            T = Y if int(Y.max()) <= 3037000499 else Y.astype(object)
                            lhs = T[...,1:-1]**2
                            rhs = T[...,:-2]*T[...,2:]
                            eligible = rhs>0
                            counts[j][1] += int(eligible.sum())
                            counts[j][2] += int(((lhs==rhs)&eligible).sum())
                            bad = lhs<rhs
                            if bad.any():
                                pos = tuple(np.argwhere(bad)[0])
                                print("LC FAIL: family,powers,H,direction,remaining indices,center,slice",
                                      family,(a,b,c),H,j,pos[:-1],pos[-1]+1,Y[pos[:-1]].tolist())
                                return
                            if eligible.any():
                                # Floating point only nominates an illustrative tight triple.
                                ratios = np.full(rhs.shape,np.inf)
                                np.divide(lhs.astype(float),rhs.astype(float),where=eligible,out=ratios)
                                p = np.unravel_index(ratios.argmin(),ratios.shape)
                                rat = Fraction(int(lhs[p]),int(rhs[p]))
                                if j not in best or rat < best[j][0]:
                                    best[j] = (rat,family,(a,b,c),tuple(map(int,p[:-1])),
                                               int(p[-1])+1,Y[p[:-1]].tolist())
        print("H, family/power cases:",H,tested)
        print("direction: [nonzero slices, positive-neighbor determinants, equalities]",counts)
        print("tight samples (ratio,family,powers,remaining indices,center,slice):",best,flush=True)

scan()
```
