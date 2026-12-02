```python
# Try to certify the whole search family, not just another finite grid.
# Write F=N^2/2-2*sum_edge(a_i*a_j). Spectral Turan bounds lambda_1^2
# by (1-1/omega)*2m, and n^2*(1-1/omega)-2m >= F.
# The remaining positive energy is at most s^-(H), where
# H=diag(sqrt(a)) (J-A(C5)) diag(sqrt(a)), by rank-one interlacing.
# Thus s^-(H) <= (2/3)*F suffices for every r>=1.
from itertools import permutations
import numpy as np

def target(a):
    N=sum(a)
    E=sum(a[i]*a[(i+1)%5] for i in range(5))
    return 400*(N*N-4*E)  # 1200 times (2/3)*F

def margins(a):
    E=sum(a[i]*a[(i+1)%5] for i in range(5))
    L=sum(a[i]*a[(i+2)%5] for i in range(5))
    # Bound 1: use the negative part of the unweighted J-A(C5).
    # Its squared diagonal and doubled squared edge/nonedge entries are
    # respectively <= 1/16, 1/80, 2/25.
    y=[target(a)-75*sum(z*z for z in a)-15*E-96*L]
    for i in range(5):
        A,B,u,t,v=(a[(i+j)%5] for j in range(5))
        # Unit Gram vectors e1,e2,e1,(e1+e2)/2,e2 on these five cells.
        # After subtracting the Gram matrix and dropping the nonnegative
        # diagonal at t, the residual is switchable to a nonnegative
        # weighted graph: a star at t plus the edge uv. It has at most
        # two eigenvalues of each sign (delete t); trace zero and Perron
        # therefore bound its negative energy by half its squared trace norm.
        d=target(a)-1200*u*v-300*t*(A+B+u+v)
        y.append(d)
        # Also test the stronger sufficient polynomial obtained by dropping
        # the nonnegative side-imbalance square, to avoid subdivisions
        # at boundary equality on (A+u)=(B+v).
        y.append(d-400*(A+u-B-v)**2)
    return y

def canonical(order):
    return min(tuple((sgn*j+k)%5 for j in order)
               for sgn in (1,-1) for k in range(5))

eye=np.eye(5,dtype=np.int64)
H=np.zeros((11,5,5),dtype=np.int64)
for i in range(5):
    for j in range(5):
        v=np.array(margins(eye[i]+eye[j]))
        H[:,i,j]=v-np.array(margins(eye[i]))-np.array(margins(eye[j]))
# H represents twice each margin, including its diagonal.
def visit(T,depth=0):
    global leaves,unresolved,witness,maxdepth
    Z=T@H@T.T
    ok=np.flatnonzero(Z.min(axis=(1,2))>=0)
    if len(ok):
        leaves+=1
        used[int(ok[0])]+=1
        maxdepth=max(maxdepth,depth)
        return
    if depth==12:
        unresolved+=1
        if witness is None:
            v=T.sum(axis=0)
            witness=(T.tolist(),margins(v))
        return
    # Split the projective simplex on a longest edge. Rows are primitive
    # integer rays, so use their masses to compare projective lengths.
    V=T/T.sum(axis=1)[:,None]
    i,j=np.unravel_index(np.sum((V[:,None]-V[None,:])**2,axis=2).argmax(),(5,5))
    mid=T[i]+T[j]
    mid//=np.gcd.reduce(mid)
    for k in (i,j):
        child=T.copy()
        child[k]=mid
        visit(child,depth+1)

orders=[p for p in permutations(range(5)) if canonical(p)==p]
print("inequivalent order cones:",len(orders))
leaves=unresolved=maxdepth=0
witness=None
used=[0]*11
for p in orders:
    T=np.cumsum(eye[list(p)],axis=0)
    visit(T)
print("certified leaves:",leaves,"unresolved:",unresolved,"max certified depth:",maxdepth)
print("certificate use counts:",used)
if witness is not None: print("first unresolved rays and center margins:",witness)
```
