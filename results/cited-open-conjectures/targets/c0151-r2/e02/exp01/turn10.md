```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import itertools as it
import math
from fractions import Fraction
import numpy as np

# Exhaust the three-new-type case as well. Independently count the templates
# admitting a homomorphism back to the fixed core: for those, the smallest
# merged bag argument applies for ALL positive weights, not just this scan.
t, N, scale = 10, 16, 10**7
core = np.array([[int((i-j)%7 not in (0,1,6)) for j in range(7)]
                 for i in range(7)], dtype=np.int64)
cp = list(it.combinations(range(7),2))
tri = [sum(1<<i for i in q) for q in it.combinations(range(7),3)
       if all(core[i,j] for i,j in it.combinations(q,2))]
allowed = [a for a in range(128) if all(a&q!=q for q in tri)]
ind = [not any(core[i,j] and m>>i&1 and m>>j&1 for i,j in cp)
       for m in range(128)]
nb = [sum(int(v)<<i for i,v in enumerate(row)) for row in core]
cl = {a:[i for i,m in enumerate(nb) if m&a==a] for a in allowed}
actions = [[sum(1<<((d*i+b)%7) for i in range(7) if a>>i&1)
            for a in range(128)] for d in (-1,1) for b in range(7)]

def generate(k):
    ep = list(it.combinations(range(k),2))
    perms = list(it.permutations(range(k)))
    def transform(f,s):
        return sum(((f>>ep.index(tuple(sorted((s[i],s[j])))))&1)<<b
                   for b,(i,j) in enumerate(ep))
    tf = {s:[transform(f,s) for f in range(1<<len(ep))] for s in perms}
    labeled = hom = homreps = 0
    reps = []
    for q in it.combinations_with_replacement(allowed,k):
        imgs = [tuple(g[a] for a in q) for g in actions]
        if q != min(tuple(sorted(x)) for x in imgs):
            continue
        stab = [s for x in imgs for s in perms if tuple(x[i] for i in s)==q]
        wt,rem = divmod(14*math.factorial(k),len(stab))
        assert not rem
        for f in range(1<<len(ep)):
            es = [e for b,e in enumerate(ep) if f>>b&1]
            if any(not ind[q[i]&q[j]] for i,j in es):
                continue
            if k==3 and f==7 and (q[0]&q[1]&q[2]):
                continue
            orbit = {tf[s][f] for s in stab}
            if f!=min(orbit):
                continue
            mass = wt*len(orbit)
            labeled += mass
            h = any(all(core[c[i],c[j]] for i,j in es)
                    for c in it.product(*(cl[a] for a in q)))
            if h:
                hom += mass
                homreps += 1
            reps.append((q,f))
    print("types,total labeled,all-weight core-homomorphic labeled,"
          "total orbit reps,core-homomorphic reps:",
          7+k,labeled,hom,len(reps),homreps,flush=True)
    return reps,labeled

for k in (1,2,3):
    reps,labeled = generate(k)

A = np.zeros((len(reps),t,t),dtype=np.int64)
A[:,:7,:7] = core
for h,(q,f) in enumerate(reps):
    for j,m in enumerate(q,7):
        A[h,:7,j] = A[h,j,:7] = [(m>>i)&1 for i in range(7)]
    for b,(i,j) in enumerate(it.combinations(range(7,10),2)):
        A[h,i,j] = A[h,j,i] = (f>>b)&1
for q in it.combinations(range(t),4):
    assert not np.logical_and.reduce([A[:,i,j] for i,j in it.combinations(q,2)]).any()

bars = np.array(list(it.combinations(range(1,N+1),t)),dtype=np.int64)
W = bars.copy()
W[:,1:] -= bars[:,:-1]
ns = bars[:,-1]
assert np.min(W)==1 and np.array_equal(W.sum(axis=1),ns)
ii,jj = np.triu_indices(t)
features = (W[:,ii]*W[:,jj]*(1+(ii!=jj))).astype(float)
eps = list(it.combinations(range(t),2))

def factors(A,w,d,sign=None):
    v = np.sqrt(w)
    l,U = np.linalg.eigh(v[..., :,None]*A*v[...,None,:])
    def make(s):
        return np.rint(d*U*np.sqrt(np.maximum(s*l,0))[...,None,:]
                       /v[..., :,None]).astype(np.int64)
    return (make(1),make(-1)) if sign is None else make(sign)

lo = hi = Fraction(0)
fine = 0
def exact(G,w):
    global lo,hi,fine
    fine += 1
    n = int(w.sum())
    z,y = factors(G,w,32768)
    z,y = z.astype(object),y.astype(object)
    ww = np.outer(w,w).astype(object)
    P = z@z.T
    L,Q = int((ww*G*P).sum()),int((ww*P**2).sum())
    lb = Fraction(9*L*L,4*n*n*Q) if L>0 else Fraction(0)
    if L>0 and 9*L*L>4*n*n*Q:
        print("HIT: edges, integer weights, integer Gram rows, L,Q,n:",
              [(i,j) for i,j in eps if G[i,j]],w.tolist(),z.tolist(),
              L,Q,n,flush=True)
        raise SystemExit
    H = 32768**2*G + y@y.T
    ub = Fraction(9*int((ww*H**2).sum()),4*n*n*32768**4)
    assert lb<=ub
    lo,hi = max(lo,lb),max(hi,ub)

# Get a running lower bound from actual graph/weight pairs. All templates
# below are still exhaustively processed, including these seeds.
order = np.argsort(-A.sum(axis=(1,2)),kind="stable")
for h in order[:25]:
    for q in it.combinations(range(t),3):
        if all(A[h,i,j] for i,j in it.combinations(q,2)):
            w = np.ones(t,dtype=np.int64)
            w[list(q)] = 3
            exact(A[h],w)

def thresholds(d):
    c = int(lo*scale)
    return np.array([4*i*i*d**4*c//scale for i in range(N+1)],dtype=np.int64)

seen = shared_pass = indiv_pass = 0
for off in range(0,len(order),96):
    B = A[order[off:off+96]]
    y = factors(B,np.ones((len(B),t)),32,-1)
    H = 9*(32**2*B+y@y.swapaxes(1,2))**2
    assert int(H.max())*N*N < 2**52
    # This floating matmul is exact: all partial sums are nonnegative
    # integers below 2^52. Rejections are by integer upper bounds.
    z = (features @ H[:,ii,jj].T.astype(float)).astype(np.int64)
    u,h = np.nonzero(z>thresholds(32)[ns,None])
    seen += len(W)*len(B)
    shared_pass += len(h)
    for j in range(0,len(h),1024):
        x,g = W[u[j:j+1024]], B[h[j:j+1024]]
        n = x.sum(axis=1)
        y = factors(g,x,256,-1)
        T = 256**2*g + y@y.swapaxes(1,2)
        assert 9*N*N*int(abs(T).max())**2 < 2**63
        num = 9*((x[:,:,None]*x[:,None,:])*(T*T)).sum(axis=(1,2))
        ids = np.flatnonzero(num>thresholds(256)[n])
        indiv_pass += len(ids)
        if len(ids):
            ids = ids[np.argsort(-num[ids]/n[ids]**2)]
            for a in ids:
                if int(num[a])*scale > 4*int(n[a])**2*256**4*int(lo*scale):
                    exact(g[a],x[a])
assert seen==math.comb(N,t)*len(A)
print("exhaustive t=10, orders 10..16: positive ordered weights per template,"
      " pairs before symmetry, pairs scanned, shared pass, individual pass, fine:",
      len(W),len(W)*labeled,seen,shared_pass,indiv_pass,fine,flush=True)
print("exhaustive maximum 9s+/(4n^2) in units 1e-7:",
      int(lo*scale),-((-hi*scale)//1),flush=True)
```
