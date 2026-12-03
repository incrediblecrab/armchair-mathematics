```python
import numpy as np
from itertools import product, combinations
from functools import reduce
from math import gcd, sqrt
from time import monotonic

start = monotonic()
T = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]], dtype=float)
edges = list(combinations(range(4), 2))
target = sqrt(2)

def unit(x):
    x = np.asarray(x, dtype=float)
    return x / np.linalg.norm(x, axis=-1, keepdims=True)

def piece(h):
    # Retain the nonpositive side, including vertices on the cut.
    h = np.asarray(h, dtype=float)
    pts = [T[i] for i in range(4) if h[i] <= 0]
    for i,j in edges:
        if h[i]*h[j] < 0:
            pts.append((h[j]*T[i]-h[i]*T[j])/(h[j]-h[i]))
    X = np.array(pts)
    F = unit(np.vstack((T, h@T)))
    i,j = np.triu_indices(len(X),1)
    return X,F,i,j

def costs(P, normals):
    X,F,i,j = P
    N = unit(np.atleast_2d(normals))
    H = N@X.T
    S = np.sort(H,axis=1)
    # All vertex chords are safe: they lie in the polytope, and include every edge.
    D = H[:,j]-H[:,i]
    Z = S[:,:,None]-H[:,None,i]
    active = ((S[:,:,None] >= np.minimum(H[:,i],H[:,j])[:,None,:]-2e-14) &
              (S[:,:,None] <= np.maximum(H[:,i],H[:,j])[:,None,:]+2e-14))
    t = np.clip(Z / np.where(abs(D)>1e-14,D,1.)[:,None,:],0.,1.)
    G = F[None,:,:] - (N@F.T)[:,:,None]*N[:,None,:]
    length = np.linalg.norm(G,axis=2)
    G /= np.maximum(length,1e-15)[:,:,None]
    V = X@G.transpose(0,2,1)
    Vc = V[:,None,i,:] + t[:,:,:,None]*(V[:,None,j,:]-V[:,None,i,:])
    W = (np.where(active[:,:,:,None],Vc,-10.).max(axis=2)
         - np.where(active[:,:,:,None],Vc,10.).min(axis=2))
    W = np.where(length[:,None,:]>1e-10,W,10.)
    # Between consecutive vertex heights each directional width is affine.
    # Intersect the inequalities saying line k is no higher than every other line.
    d = W[:,:,:,None]-W[:,:,None,:]
    d[abs(d)<2e-13] = 0.
    a,b = d[:,:-1],d[:,1:]
    cross = np.divide(a,a-b,out=np.zeros_like(a),where=a!=b)
    lo = np.where((a>0)&(b<=0),cross,0.).max(axis=-1)
    hi = np.where((a<=0)&(b>0),cross,1.).min(axis=-1)
    priority = np.arange(len(F))[:,None]>np.arange(len(F))[None,:]
    empty = (((a>0)&(b>0)) | ((a==0)&(b==0)&priority)).any(axis=-1)
    span = np.where(empty,0.,np.maximum(hi-lo,0.))
    avg = ((2.-lo-hi)*W[:,:-1]+(lo+hi)*W[:,1:])/2.
    return (np.diff(S,axis=1)*(span*avg).sum(axis=-1)).sum(axis=1)

# Quotient the cut by all vertex permutations, side exchange and positive scaling.
def key(h):
    g = reduce(gcd,map(abs,h))
    return min(tuple(sorted(x//g for x in h)),tuple(sorted(-x//g for x in h)))

cuts = set()
for n in product(range(-3,4),repeat=3):
    vals = (T@np.array(n)).astype(int)
    for k in range(min(vals)+1,max(vals)):
        cuts.add(key(tuple(int(x)-k for x in vals)))

ints = [n for n in product(range(-2,3),repeat=3)
        if any(n) and next(x for x in n if x)!=-abs(next(x for x in n if x))
        and reduce(gcd,map(abs,n))==1]
z = (np.arange(100)+.5)/100
ang = np.arange(100)*np.pi*(3-sqrt(5))
fib = np.stack((np.sqrt(1-z*z)*np.cos(ang),np.sqrt(1-z*z)*np.sin(ang),z),axis=1)
N = unit(np.vstack((np.eye(3),ints,fib)))

def refine(P, n):
    n = unit(n)
    v = costs(P,n)[0]
    angles = np.arange(12)*np.pi/6
    step = .13
    for _ in range(42):
        e = unit(np.cross(n,np.eye(3)[np.argmin(abs(n))]))
        f = np.cross(n,e)
        dirs = unit(n + step*(np.cos(angles)[:,None]*e+np.sin(angles)[:,None]*f))
        vals = costs(P,dirs)
        idx = np.argmin(vals)
        if vals[idx]<v-2e-13:
            v,n = vals[idx],dirs[idx]
        else:
            step *= .47
            if step < 3e-7:
                break
    return v,n

assert np.isclose(costs(piece([-1,-1,1,1]),[[1,0,0]])[0],target/2)
results = []
for k in sorted(cuts):
    parts = [piece(np.array(k)*s) for s in (1,-1)]
    dirs = np.vstack((N,unit(np.array(k)@T)))
    vals = [costs(p,dirs) for p in parts]
    best = [int(np.argmin(a)) for a in vals]
    coord = sum(a[:3].min() for a in vals)/target
    ratio = sum(a[b] for a,b in zip(vals,best))/target
    results.append((ratio,coord,k,[dirs[b] for b in best]))
results.sort(key=lambda r:r[0])
eq = [k for r,c,k,ns in results if abs(c-1)<1e-10]
bench = [k for r,c,k,ns in results if abs(c-169/168)<1e-10]
print("cuts:",len(cuts),"coordinate-normal equalities:",eq,"169/168:",bench)
print("lowest grid ratios strictly above 1:",
      [(round(r,9),k) for r,c,k,ns in results if r>1+1e-9][:10])
todo = [row for rank,row in enumerate(results)
        if rank<25 or row[2] in bench or row[2] in eq]
refined = []
for r,c,k,ns in todo:
    vs = [refine(piece(np.array(k)*s),n) for s,n in zip((1,-1),ns)]
    refined.append((sum(x[0] for x in vs)/target,k,c,r,[x[1] for x in vs]))
refined.sort(key=lambda row:row[0])
for ratio,k,c,r,ns in refined[:14]:
    print(k,"coordinate/grid/refined",*(round(x,12) for x in (c,r,ratio)),
          "normals",np.round(ns,7).tolist())
print("elapsed",round(monotonic()-start,2))
```
