```python
from fractions import Fraction as F
from itertools import product
from math import comb, lcm
import numpy as np
import sympy as sp

# Remove the cutoff on u. Normalize all weights by u, write k=1/u,
# and relax j to the entire real interval [0,N].
def polynomials(q, X, Y, Z, T):
    s, m, n = q*q+1, q+1, q*(q+1)
    N = s*m
    x = F(q-1,q)*X                  # v/u
    k = x*T                         # 0 <= 1/u <= v/u
    K = q*((q-1)-q*x)
    b = 1+q*x+K*Y/m
    B = b+K*(1-Y)*Z
    W1,W2,W3 = 1+n*x,1+n*x**2,1+n*x**3
    def V(c):
        return s**3-3*s*s*W2-2*q*s*W3+N*(3*c*W2-c**3)
    def f(c):
        f2 = -6*s*s+3*N*c*c+3*s*(W2+(s-m*c)*W1)
        f1 = 11*s-2*N*c+(2*q-3)*s*W1
        return f2+k*f1-6*k*k
    # S(c)=6Q(c)/u^3=V(c)+k*f(c) for all planes at weight c.
    # Per heavy plane the V increment is -(B-b)*H, and the S
    # increment is (B-b)*(-H+k*C). For B>b and v>0, H>0.
    # At the extrapolated zero of V(j), S(j)=k*R/H.
    H = B*B+B*b+b*b-3*W2
    C = 3*(B+b-W1)-2*k
    return V(B)+k*f(B), H*f(b)+C*V(b)

# Certify S(B)>=0 OR R>=0 on a covering by rational boxes. S(j)
# decreases: for an integer plane weight c>=u+qv,
# Qp(c+1)-Qp(c)=binom(u,2)+n*binom(v,2)-binom(c,2)<0.
deg = (4,4,3,3)
def inverse_bernstein(d):
    M = sp.Matrix([[F(comb(d,j)*i**j*(d-i)**(d-j),d**d)
                    for j in range(d+1)] for i in range(d+1)]).inv()
    den = lcm(*(int(z.q) for z in M))
    return np.array([[int(v*den) for v in row] for row in M.tolist()],dtype=object)
mats = [inverse_bernstein(d) for d in deg]
shape = tuple(d+1 for d in deg)
def coefficients(q):
    vals = np.empty(shape+(2,),dtype=object)
    for idx in np.ndindex(shape):
        vals[idx] = polynomials(q,*(F(i,d) for i,d in zip(idx,deg)))
    den = lcm(*(z.denominator for z in vals.flat))
    vals = np.array([int(z*den) for z in vals.flat],dtype=object).reshape(vals.shape)
    for axis,mat in enumerate(mats):
        vals = np.moveaxis(np.tensordot(mat,vals,axes=([1],[axis])),0,axis)
    return vals

def bisect(A,axis):
    a = np.moveaxis(A,axis,0)
    d = len(a)-1
    l,r = np.empty_like(a),np.empty_like(a)
    for i in range(d+1):
        l[i],r[d-i] = a[0]*(1<<(d-i)),a[-1]*(1<<(d-i))
        a = a[1:]+a[:-1]
    return np.moveaxis(l,0,axis),np.moveaxis(r,0,axis)

def prove(q):
    A = coefficients(q)
    stack = [(A,(0,0,0,0),(0,0,0,0),0)]
    counts = [0,0]
    depth = 0
    while stack:
        A,idx,levels,h = stack.pop()
        depth = max(h,depth)
        if A[...,1].min()>=0:
            counts[1]+=1
            continue
        if A[...,0].min()>=0:
            counts[0]+=1
            continue
        for corner in product(range(2),repeat=4):
            i = tuple(c*d for c,d in zip(corner,deg))
            if max(A[i])<0:
                coords=tuple(F(v+c,2**l) for v,c,l in zip(idx,corner,levels))
                return "relaxation obstruction",coords,polynomials(q,*coords)
        if h>=32 or sum(counts)>10000:
            return "unresolved",counts,depth,idx,levels
        axis=h%4
        L,R=bisect(A,axis)
        ll=list(levels); ll[axis]+=1
        for side,child in enumerate((L,R)):
            ii=list(idx); ii[axis]=2*ii[axis]+side
            stack.append((child,tuple(ii),tuple(ll),h+1))
    return "certified all integral weights and all placements",counts,depth

for q in (2,3,4,5,7,8,9,11,13,16,19,23,32,64,127,256):
    print(q,prove(q),flush=True)
```
