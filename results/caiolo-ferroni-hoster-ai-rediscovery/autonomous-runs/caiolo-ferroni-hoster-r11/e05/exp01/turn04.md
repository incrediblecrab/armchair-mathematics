```python
from functools import cache
from itertools import product
from collections import Counter
from math import comb
import numpy as np

# Test a size-dependent separation criterion on the two open rank-9 tails.
# If g_j^2 > 4 g_{j-1} g_{j+1} throughout, the quartic is strictly
# real-rooted (Kurtz). Certify the inequalities as multivariate polynomials
# in the four *independent* size increments using exact forward differences.

@cache
def bits(m):
    return tuple(i+1 for i in range(m.bit_length()) if m >> i & 1)

@cache
def gauss(n,k,q):
    return 1 if k in (0,n) else gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

def differences(A,axis):
    V = np.moveaxis(A,axis,0)
    B = np.empty_like(V)
    for k in range(len(B)):
        B[k] = V[0]
        if len(V)>1:
            V = V[1:]-V[:-1]
    return np.moveaxis(B,0,axis)

@cache
def leaf(s,kind):
    d = s-1 if kind=='U' else comb(s,2)
    A = np.empty((d+2,1 << (s-1)),dtype=object)
    for h,mask in product(range(d+2),range(A.shape[1])):
        u = s+h if kind=='U' else s
        c = 1
        for k in reversed(bits(mask)):
            c *= comb(u,k) if kind=='U' else gauss(u,k,2+h)
            u = k
        A[h,mask] = c
    A = differences(A,0)
    assert not any(A[-1])
    return A[:-1]

@cache
def splits(mask,s,t):
    R = bits(mask)
    C = Counter()
    for delta in product(*(range(hi-lo+1) for lo,hi in zip((0,)+R,R))):
        x = i = j = 0
        for h,dx in zip(R,delta):
            x += dx
            y = h-x
            if x>s or y>t:
                break
            if 0<x<s: i |= 1 << (x-1)
            if 0<y<t: j |= 1 << (y-1)
        else:
            C[i,j] += 1
    return tuple((i,j,k) for (i,j),k in C.items())

@cache
def branch(a,s,t,k,l):
    X,Y = leaf(s,k),leaf(t,l)
    V = np.zeros((len(X),len(Y),1 << (a-1)),dtype=object)
    for mask in range(V.shape[2]):
        for i,j,c in splits(mask,s,t):
            V[:,:,mask] += X[:,i,None]*Y[None,:,j]*c
    return V.reshape(-1,V.shape[2])

@cache
def kernel(r,a,b):
    T = np.zeros(((r+1)//2,1 << (a-1),1 << (b-1)),dtype=object)
    for mask in range(1 << (r-1)):
        R = bits(mask)
        p = [(-1)**(r+len(R)+1)]
        for lo,hi in zip((0,)+R,R+(r,)):
            e = hi-lo-int(hi==r)
            z = [0]*(len(p)+e)
            for i,c in enumerate(p):
                for j in range(e+1):
                    z[i+j] += c
            p = z
        g = []
        for j in range((r+1)//2):
            g.append(p[j]-sum(c*comb(r-1-2*i,j-i) for i,c in enumerate(g)))
        for i,j,c in splits(mask,a,b):
            for h,z in enumerate(g):
                T[h,i,j] += z*c
    return T

@cache
def left(r,a,b,s,t,k,l):
    F = branch(a,s,t,k,l)
    return tuple(F @ w for w in kernel(r,a,b))

@cache
def pascal(n):
    return np.array([[comb(i,j) if j<=i else 0 for j in range(n)]
                     for i in range(2*n-1)],dtype=object)

def expand(A,axis):
    V = np.moveaxis(A,axis,0)
    n = len(V)
    V = (pascal(n) @ V.reshape(n,-1)).reshape((2*n-1,)+V.shape[1:])
    return np.moveaxis(V,0,axis)

def test(layout,kinds):
    r,a,b,s,t,u,v = layout
    k,l,m,n = kinds
    ds = tuple(len(leaf(rank,kind)) for rank,kind in zip(layout[3:],kinds))
    F = left(r,a,b,s,t,k,l)
    G = branch(b,u,v,m,n)
    Q = np.array([w @ G.T for w in F],dtype=object).reshape((5,)+ds)
    assert np.all(Q >= 0) and np.all(Q[:,0,0,0,0] > 0)
    for axis in sorted(range(1,5),key=lambda j:-ds[j-1]):
        Q = expand(Q,axis)
    results = []
    for j in (1,2,3):
        A = Q[j]**2 - 4*Q[j-1]*Q[j+1]
        bad_values = int(np.count_nonzero(A<=0))
        for axis in sorted(range(4),key=lambda k:-ds[k]):
            A = differences(A,axis)
        neg = int(np.count_nonzero(A<0))
        if neg:
            witness = tuple(int(i) for i in np.unravel_index(int(A.argmin()),A.shape))
        else:
            witness = None
        results.append((bad_values,neg,witness))
        assert A[0,0,0,0]>0
    return results

for layout in [(9,5,7,3,4,4,6),(9,6,8,4,5,3,6)]:
    outcomes = Counter()
    for k,l,m in product('UP',repeat=3):
        kinds = k+l+m+'P'
        z = test(layout,kinds)
        outcomes['certified' if all(n==0 for _,n,_ in z) else 'inconclusive'] += 1
        print(layout,kinds,"(nonpositive grid values, negative Newton coefficients, witness index)",z,flush=True)
    print("summary",layout,dict(outcomes),flush=True)
```
