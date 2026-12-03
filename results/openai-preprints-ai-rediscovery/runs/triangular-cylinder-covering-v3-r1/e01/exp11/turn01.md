```python
import numpy as np
from itertools import product
from numpy.polynomial.legendre import leggauss
from math import sqrt, pi

V = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]], dtype=float)
r = 1/sqrt(3)
R0 = sqrt(2)*r
def centered(R):
    return pi*R**2-4*(R**2*np.arccos(r/R)-r*np.sqrt(max(0,R**2-r**2)))
print("centered masses at r, sqrt(2)r, 1:", [centered(R) for R in [r,R0,1.]])

# Slices x=const are rectangles |p|<=(1+x)/sqrt(2), |q|<=(1-x)/sqrt(2),
# in the orthonormal coordinates p=(y+z)/sqrt(2), q=(y-z)/sqrt(2).
# Integrate the q chord exactly, then do split Gaussian quadrature in p and x.
nodes, weights = leggauss(48)
def mass(t,R):
    lo, hi = max(-1,t-R), min(1,t+R)
    if lo >= hi: return 0.
    # Split into panels in x; p intervals are split at every arcsin transition.
    e = np.linspace(lo,hi,13)
    x = ((e[1:]+e[:-1])[:,None]/2+np.diff(e)[:,None]/2*nodes).ravel()
    wx = (np.diff(e)[:,None]/2*weights).ravel()
    D = R**2-(x-t)**2
    p0 = sqrt(2)*t
    b, q = (1+x)/sqrt(2), (1-x)/sqrt(2)
    L = np.maximum(-np.sqrt(D),-b-p0)
    U = np.maximum(L,np.minimum(np.sqrt(D),b-p0))
    k = np.sqrt(np.maximum(0,D-q*q))
    e = np.stack([L,np.clip(-k,L,U),np.clip(k,L,U),U])
    h = np.diff(e,axis=0)/2
    p = (e[1:]+e[:-1])[:,:,None]/2+h[:,:,None]*nodes
    z = np.sqrt(np.maximum(1e-40,D[:,None]-p**2))
    chord = (2/pi)*np.arcsin(np.minimum(1,q[:,None]/z))
    return np.sum(h*wx*(chord@weights))

# Every generic line meeting T joins two distinct faces; by symmetry use
# faces opposite V[0] and V[1]. Include edge, vertex and interior endpoints.
def face_grid(n):
    return np.array([[i,j,n-i-j] for i in range(n+1) for j in range(n+1-i)])/n
F = face_grid(16)
A = np.repeat(F@V[[1,2,3]],len(F),axis=0)
B = np.tile(F@V[[0,2,3]],(len(F),1))
length = np.linalg.norm(B-A,axis=1)
ok = length>1e-9
A,B,length = A[ok],B[ok],length[ok]
u = (B-A)/length[:,None]
def chord_data(t,v):
    a = A-t*v
    s = np.einsum('ij,ij->i',a,u)
    return s,s+length,np.maximum(0,np.einsum('ij,ij->i',a,a)-s*s)
def integral(data,R):
    a,b,d = data
    h2 = R*R-d
    # Ignore true tangencies (zero-length intersection); nearby secants
    # must still be considered when estimating the supremum.
    h = np.sqrt(np.maximum(1e-30,h2))
    return np.where(h2>1e-13,(np.arcsin(np.clip(b/h,-1,1))-
        np.arcsin(np.clip(a/h,-1,1)))/pi,0.)
H0 = integral(chord_data(0,V[0]),R0)
sat = H0>1-1e-12
print("mass quadrature check:",mass(0,R0),"sampled lines:",len(H0),"saturated:",sum(sat))
rows = []
for t in np.arange(.05,1.,.05):
    ds = [chord_data(t,v) for v in V]
    for R in np.unique(np.r_[np.arange(.20,1.76,.05),sqrt(1.5)*t,sqrt(2)*t]):
        M = mass(t,R)
        H = sum(integral(d,R) for d in ds)/4
        mx, ms = np.max(H),np.max(H[sat])
        pure = M/mx
        # The slope diagnostic tests moving away from the centered baseline;
        # also test actual mixture fractions, always using the largest sampled chord.
        mix, wbest = 4/3, 0
        if M>4/3*ms:
            for w in [.01,.025,.05,.1,.2,.3,.4,.5,.65,.8,1.]:
                val = ((1-w)*4/3+w*M)/np.max((1-w)*H0+w*H)
                if val>mix: mix,wbest = val,w
        rows.append((pure,mix,M-4/3*ms,t,R,M,mx,ms,wbest))
for i,name in enumerate(["pure mass / sampled supremum","best mixture estimate","baseline slope diagnostic"]):
    print(name, "(pure, mix, slope, t, R, M, max line, max saturated, w)")
    for row in sorted(rows,key=lambda a:-a[i])[:7]:
        print(np.round(row,7))
```
