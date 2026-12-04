```python
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

import math
from collections import Counter
from itertools import product
import numpy as np
import sympy as sp

# Strengthen the contrast certificate from turn 2. The negative-square
# energy bound is q+p-2+sum(a_i**2-1); the signed supports of a second
# eigenvector give 2*t+1 <= n-1 even when port classes are large.
x = sp.symbols("x", positive=True)
a = (1 + sp.sqrt(1+4*x))/2
assert sp.simplify(a**2-1-x - (sp.sqrt(1+4*x)-1)/2) == 0
for k in (1,2):
    # For one class the excess over its size h is increasing for h>=1.
    excess = sp.simplify(a.subs(x,k*x)**2-1-x)
    assert sp.diff(excess,x).is_positive
    bound = sp.simplify((3*excess.subs(x,1)-1)/2)
    print("moving lobes", k, "uniform screen slack at least", bound, flush=True)

# Complementary exhaustive grid on locked seeds: all but one vertex in
# each clique have mask a, and the exceptional vertex has arbitrary mask b.
# Include a=b. All 8**4 mask choices and all 8 port joins are tested.
D = 10**8
pairs = ((0,1),(0,2),(1,2))
ij = ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))
masks = list(product(range(8),repeat=2))
bits = np.array([[(s>>i)&1 for i in range(3)] for s in range(8)])
left = np.repeat(np.array(masks),64,axis=0)
right = np.tile(np.array(masks),(64,1))
joins = [(0,e&1,(e>>1)&1,0,(e>>2)&1,0) for e in range(8)]

def connected(a,b,e):
    adj = [0]*5
    def add(i,j):
        adj[i] |= 1<<j
        adj[j] |= 1<<i
    for i in range(3):
        if a>>i&1: add(3,i)
        if b>>i&1: add(4,i)
    for k,(i,j) in enumerate(pairs):
        if e>>k&1: add(i,j)
    reach = 1<<3
    for _ in range(4):
        for i in range(5):
            if reach>>i&1: reach |= adj[i]
    return reach == 31

valid = [[(i,j,64*i+j) for i,(a,b) in enumerate(masks)
          for j,(c,d) in enumerate(masks) if connected(a|b,c|d,e)]
         for e in range(8)]

def moments(q):
    out = []
    for a,b in masks:
        M = tuple((q-1)*((a>>i)&(a>>j)&1)+((b>>i)&(b>>j)&1) for i,j in ij)
        u = (M[0],M[3],M[5])
        out.append((M,tuple(u[i]*u[j] for i,j in ij),u))
    return out

def count_above(y,q,p,h,H,M,uu,vv,J):
    # Negative inertia of y/D I - A. Eliminate both cliques; scale the
    # port Schur complement by a positive scalar to make it integral.
    w = y+D
    d,g = w-q*D,w-p*D
    C = H*abs(d*g)
    F = D*D*C
    U,V,W = D*(F//d),D*(F//g),w*D*C
    K = [-F*m-U*u-V*v-W*j for m,u,v,j in zip(M,uu,vv,J)]
    for i,k in ((0,0),(1,3),(2,5)):
        K[k] += y*w*(C//h[i])
    a,b,c,d2,e,f = K
    coef = (1,a+d2+f,a*d2+a*f+d2*f-b*b-c*c-e*e,
            a*(d2*f-e*e)-b*(b*f-c*e)+c*(b*e-c*d2))
    sign,changes = True,0
    for v in coef[1:]:
        if v:
            new = v>0
            changes += new != sign
            sign = new
    return (d<0)+(g<0)+changes

results = Counter()
best = {}
unresolved = []
for p,delta,h in product((8,64,1024),range(4),((1,1,1),(1,2,7),(2,5,13))):
    q = p+delta
    H = math.prod(h)
    lc,rc = moments(q),moments(p)
    sizes = np.sqrt([q-1,1,p-1,1,*h])
    A = np.zeros((4096,7,7))
    for k in (0,2):
        A[:,k:k+2,k:k+2] = 1
        for s in (0,1):
            B = bits[(left if k==0 else right)[:,s]]
            A[:,k+s,4:] = B
            A[:,4:,k+s] = B
    A *= sizes[None,:,None]*sizes[None,None,:]
    for k in range(4):
        A[:,k,k] -= 1
    for e,J in enumerate(joins):
        for b,(i,j) in enumerate(pairs):
            val = ((e>>b)&1)*sizes[4+i]*sizes[4+j]
            A[:,4+i,4+j] = A[:,4+j,4+i] = val
        roots = np.rint(D*np.linalg.eigvalsh(A)[:,-2:]).astype(np.int64).tolist()
        m0 = (q*(q-1)+p*(p-1))//2 + sum(h[i]*h[j] for b,(i,j) in enumerate(pairs) if e>>b&1)
        for i,j,idx in valid[e]:
            M,uu,u = lc[i]
            N,vv,v = rc[j]
            mom = tuple(a+b for a,b in zip(M,N))
            m = m0 + sum(s*(a+b) for s,a,b in zip(h,u,v))
            endpoints = []
            for root,rank in zip(roots[idx],(2,1)):
                pad = 3
                while True:
                    up = root+pad
                    while up in ((q-1)*D,(p-1)*D):
                        up += 1
                    if count_above(up,q,p,h,H,mom,uu,vv,J) < rank:
                        break
                    pad *= 2
                endpoints.append(up)
            t,L = endpoints
            lower = m*D*D-L*(t+D)
            results[h,lower>0] += 1
            key = (q,p,h,masks[i],masks[j],e)
            if h not in best or lower < best[h][0]:
                best[h] = (lower,key,m,L,t)
            if lower <= 0:
                unresolved.append((lower,key,m,L,t))
print("total seed tuples:",36*8**5)
print("connected, certified m>L(t+1), by h:", sorted(results.items()))
print("smallest certified slack lower bounds /",D*D,
      "; (q,p,h,left masks,right masks,join bits), m, L and t upper numerators /",D)
for row in sorted(best.values()):
    print(row)
print("requiring refinement:",len(unresolved))
for row in sorted(unresolved)[:8]:
    print(row)
```
