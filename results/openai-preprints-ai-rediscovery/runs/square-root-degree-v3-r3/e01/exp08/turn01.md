```python
from math import comb
from itertools import product
from collections import Counter
import numpy as np
from scipy.special import betainc
from scipy.optimize import brentq

def profiles():
    for a0,a1,a2,a11,a12 in product(range(2), range(13), range(67), range(13), range(2)):
        b0,b1,b2 = a0, a1-12*a0, a2-11*a1+66*a0
        R = a12-b0-b1-b2
        T = 12*a12-a11-b1-2*b2
        b = (b0,b1,b2,4*R-T,T-3*R)
        if all(0 <= sum(b[j]*comb(12-j,k-j) for j in range(5)) <= comb(12,k)
               for k in range(3,11)):
            yield b

bs = list(profiles())
print("profiles (including lower degrees):", len(bs))
qgrid = np.linspace(0,1,1025)
hits, near = [], []
best = (0,None)
for t in range(1,17):
    # Solve Q(B_t(q))=q. The original fixed point is p=B_t(q).
    pgrid = betainc(t,17-t,qgrid)
    db = 16*comb(15,t-1)*qgrid**(t-1)*(1-qgrid)**(16-t)
    for start in range(0,len(bs),96):
        block = bs[start:start+96]
        a,b,c,d,e = np.array(block,dtype=float).T[:,:,None]
        v = (((e*pgrid+d)*pgrid+c)*pgrid+b)*pgrid+a-qgrid
        ii,jj = np.where((v[:,:-1]*v[:,1:] < 0) |
                         ((v[:,:-1] == 0) & (qgrid[:-1] > 0)))
        if not len(ii): continue
        approx = db[jj]*(((4*e[ii,0]*pgrid[jj]+3*d[ii,0])*pgrid[jj]+2*c[ii,0])*pgrid[jj]+b[ii,0])
        for i,j in zip(ii[np.abs(approx)>7],jj[np.abs(approx)>7]):
            A,B,C,D,E = block[i]
            def eq(q):
                p = betainc(t,17-t,q)
                return (((E*p+D)*p+C)*p+B)*p+A-q
            l,r = qgrid[j:j+2]
            if v[i,j] == 0:
                q = l
            elif eq(l)*eq(r) <= 0:
                q = brentq(eq,l,r,xtol=1e-15)
            else:
                continue
            p = betainc(t,17-t,q)
            slope = 16*comb(15,t-1)*q**(t-1)*(1-q)**(16-t)*(((4*E*p+3*D)*p+2*C)*p+B)
            item = (block[i],t,round(q,11),round(p,11),round(slope,9))
            if abs(slope)>best[0]: best = (abs(slope),item)
            if abs(slope)>8: hits.append(item)
            elif abs(slope)>7.9: near.append(item)
print("numerical strict hits:",len(hits),"by threshold:",sorted(Counter(x[1] for x in hits).items()))
print("best:",best,"near misses:",len(near))
print("first hits:", sorted(hits,key=lambda x:-abs(x[-1]))[:18])
```
