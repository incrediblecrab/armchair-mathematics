```python
from math import comb, floor
from itertools import product
from collections import Counter
from fractions import Fraction as F
import numpy as np
from scipy.special import betainc
from scipy.optimize import brentq

def profiles():
    weights = [[comb(12-j,k-j) if j <= k else 0 for j in range(5)] for k in range(13)]
    for a0,a1,a2,a11,a12 in product(range(2),range(13),range(67),range(13),range(2)):
        b0,b1,b2 = a0, a1-12*a0, a2-11*a1+66*a0
        R,T = a12-b0-b1-b2, 12*a12-a11-b1-2*b2
        b = (b0,b1,b2,4*R-T,T-3*R)
        if all(0 <= sum(u*v for u,v in zip(b,weights[k])) <= comb(12,k) for k in range(3,11)):
            yield b

def val(b,x):
    y = 0
    for a in reversed(b):
        y = y*x+a
    return y

def threshold(t,q):
    return sum(comb(16,k)*q**k*(1-q)**(16-k) for k in range(t,17))

# Exact certificate: on [l,r], B is increasing, and every p=B(q)
# lies in [L,R]. Enclose each term of Q'(p) on that interval.
def certify(b,t,q):
    M = 10**10
    l,r = F(floor(q*M)-1,M), F(floor(q*M)+2,M)
    if not 0 < l < r < 1:
        return None
    L,R = threshold(t,l),threshold(t,r)
    if (val(b,L)-l)*(val(b,R)-r) > 0:
        return None
    ends = [(j*b[j]*L**(j-1),j*b[j]*R**(j-1)) for j in range(1,5)]
    lo,hi = sum(min(y) for y in ends),sum(max(y) for y in ends)
    abs_lower = max(0,lo,-hi)*16*comb(15,t-1)*l**(t-1)*(1-r)**(16-t)
    if abs_lower > 8:
        return l,r,abs_lower

bs = list(profiles())
print("profiles:",len(bs))
grid = np.linspace(0,1,1025)
hits,near = [],[]
for t in range(1,17):
    pg = betainc(t,17-t,grid)
    db = 16*comb(15,t-1)*grid**(t-1)*(1-grid)**(16-t)
    for start in range(0,len(bs),96):
        block = bs[start:start+96]
        a,b,c,d,e = np.asarray(block,dtype=float).T[:,:,None]
        v = (((e*pg+d)*pg+c)*pg+b)*pg+a-grid
        ii,jj = np.where((v[:,:-1]*v[:,1:] < 0) | ((v[:,:-1] == 0) & (grid[:-1] > 0)))
        approx = db[jj]*(((4*e[ii,0]*pg[jj]+3*d[ii,0])*pg[jj]+2*c[ii,0])*pg[jj]+b[ii,0])
        for i,j in zip(ii[np.abs(approx)>7],jj[np.abs(approx)>7]):
            coeff = block[i]
            def eq(q):
                return val(coeff,betainc(t,17-t,q))-q
            l,r = grid[j:j+2]
            if eq(l)*eq(r) > 0:
                continue
            q = brentq(eq,l,r,xtol=1e-15)
            p = betainc(t,17-t,q)
            slope = val([k*coeff[k] for k in range(1,5)],p)*16*comb(15,t-1)*q**(t-1)*(1-q)**(16-t)
            item = (abs(slope),coeff,t,q,p,slope)
            near.append(item)
            if abs(slope)>8:
                cert = certify(coeff,t,q)
                if cert:
                    hits.append((item,cert))

print("certified hits:",len(hits),"distinct profiles:",len({h[0][1] for h in hits}))
print("by threshold:",sorted(Counter(h[0][2] for h in hits).items()))
for (s,b,t,q,p,signed),(l,r,bound) in sorted(hits,reverse=True)[:12]:
    print("Q coeffs:",b,"t:",t,"q bracket:",str(l),str(r),"p approx:",round(p,9),
          "signed slope approx:",round(signed,9),"certified |slope| >",int(bound*10**6)/10**6)
if near:
    print("best numerical crossing:",max(near))
```
