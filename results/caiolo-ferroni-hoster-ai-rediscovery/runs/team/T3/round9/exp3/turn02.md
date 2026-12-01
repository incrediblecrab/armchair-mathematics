```python
from fractions import Fraction
from itertools import chain
from collections import Counter
from math import comb
import numpy as np

B = {
 5: [(-242,-6673,-11718,-16),(81,4684,19278,5216),(135,6955,26821,6904),(171,7975,28994,7118),(195,8351,28730,6721),(211,8402,27405,6091)],
 6: [(-728,-43411,-184292,-51416),(243,29536,248734,232536),(405,44101,351103,314996),(513,50833,384806,332216),(585,53485,386592,321483),(633,54045,374100,299583),(665,53572,355877,274132)],
 7: [(-2186,-271421,-2341578,-2239536,-272),(729,181972,2834958,6110640,1087216),(1215,272443,4035733,8394960,1451384),(1539,314815,4458382,8974986,1509808),(1755,331987,4513840,8807521,1441832),(1899,336139,4402016,8331941,1326346),(1995,333791,4220966,7751427,1198169),(2059,328442,4018705,7158755,1072259)],
 8: [(-6560,-1661807,-26394896,-57955392,-10494592),(2187,1106968,29934190,124149656,73897232),(3645,1659445,42835087,172115180,99917144),(4617,1919761,47549942,185604944,105244536),(5265,2026573,48364552,183728423,101825116),(5697,2053789,47381336,175379613,95005756),(5985,2041069,45639624,164724131,87188097),(6177,2009757,43652352,153692625,79427586),(6305,1971292,41667953,143142944,72155219)]
}

# For counts n_h with sum h*n_h=3k, the polynomial is sum n_h*U_h/(3k).
U = {k:[tuple(h*a+3*k*b for a,b in zip(bs[0],bs[h]))
        for h in range(1,k+1)] for k,bs in B.items()}

def cleared(g, x):
    a,b = x.numerator,x.denominator
    return sum(c*(-a)**i*b**(len(g)-1-i) for i,c in enumerate(g))

for group in ((5,6),(7,8)):
    polys = list(chain.from_iterable(U[k] for k in group))
    m = len(polys[0])-1
    assert all(min(p)>0 for p in polys)
    points = None
    for height in range(1,65):
        xs = sorted({Fraction(a,b) for a in range(1,height+1) for b in range(1,height+1)})
        seq = []
        for x in xs:
            if min((-1)**(1+len(seq))*cleared(p,x) for p in polys)>0:
                seq.append(x)
                if len(seq)==m-1:
                    points=seq
                    break
        if points is not None:
            break
    assert points
    print("shared points from zero towards -infinity",group,[str(-x) for x in points])
    for k in group:
        us = U[k]
        mins = [min((-1)**(i+1)*cleared(p,x) for p in us) for i,x in enumerate(points)]
        print("k, min U_h constant, signed cleared minima, min leading:",k,
              min(p[0] for p in us),mins,min(p[-1] for p in us))

def paper41(rows):
    k = len(rows)
    n = 3*k
    masks = np.arange(1<<n, dtype=np.int32)
    occ = np.zeros(masks.size,dtype=np.int8)
    dirs = np.zeros(masks.size,dtype=np.int64)
    for i,(a,b,c) in enumerate(rows):
        local = (masks >> (3*i)) & 7
        occ += local!=0
        sides = np.array([0,0,0,1<<a,0,1<<b,1<<c,(1<<a)|(1<<b)],dtype=np.int64)
        dirs |= sides[local]
    rk = occ + (dirs!=0).astype(np.int8) + ((dirs & (dirs-1))!=0).astype(np.int8)
    flat = np.ones(masks.size,dtype=bool)
    for j in range(n):
        bit = 1<<j
        flat &= ((masks & bit)!=0) | (rk[masks | bit]>rk)
    H = {0:(1,)}
    for top in map(int,np.flatnonzero(flat)[1:]):
        sub = np.array([0],dtype=np.int32)
        left = top
        while left:
            bit = left & -left
            sub = np.concatenate((sub,sub|bit))
            left -= bit
        r = int(rk[top])
        # Inclusion-exclusion over spanning subsets of each contraction (M|top)/A.
        mu = (rk[sub]==r).astype(np.int64)
        step = 1
        while step < len(mu):
            blocks = mu.reshape(-1,2*step)
            blocks[:,:step] -= blocks[:,step:]
            step *= 2
        nonzero = np.flatnonzero(mu)
        assert np.all(flat[sub[nonzero]])
        assert np.all(mu[nonzero]*(1-2*((r-rk[sub[nonzero]])%2))>0)
        v = [abs(int(mu[0]))] + [0]*(r-1)
        for j in nonzero[r-rk[sub[nonzero]]>=2]:
            a = int(sub[j])
            gap = r-int(rk[a])
            for i,c in enumerate(H[a]):
                add = abs(int(mu[j]))*c
                for shift in range(1,gap):
                    v[i+shift] += add
        H[top] = tuple(v)
    return H[(1<<n)-1],len(H)

for rows in ([(0,1,2)]*6, [(0,1,2),(0,1,3),(0,2,4),(1,3,4),(0,3,5),(2,6,7)]):
    hs = sorted(Counter(chain.from_iterable(rows)).values(),reverse=True)
    g = tuple(a+sum(B[6][h][i] for h in hs) for i,a in enumerate(B[6][0]))
    d = 7
    predicted = tuple(sum(c*comb(d-2*i,j-i) for i,c in enumerate(g) if i<=j<=d-i)
                      for j in range(d+1))
    found,nf = paper41(rows)
    assert found==predicted
    print("subset ranks + (4.1):",hs,"flats",nf,"gamma",g,"H*",found,flush=True)
```
