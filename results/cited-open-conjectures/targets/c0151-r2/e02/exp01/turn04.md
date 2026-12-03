```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools as it
import numpy as np
from math import gcd
from functools import reduce
from time import monotonic

# Seek an upper certificate for ALL bag sizes at eight types. If Y is PSD
# on the types, duplicating its rows and columns gives a PSD blow-up, so
# s+ <= ||A_blowup + Y_blowup||_F^2. The latter is quadratic in the sizes.
# At optional edges take the worse of the two squared residuals: the
# resulting certificate applies to every subgraph with the same core.
t = 8
p = list(it.combinations(range(t),2))
core = np.array([[int((i-j)%7 not in (0,1,6)) for j in range(7)]
                 for i in range(7)], dtype=np.int64)
perms0 = np.array(list(it.permutations(range(t))), dtype=np.int8)
eye = np.eye(t,dtype=np.int64)
labels = 3*np.eye(3,dtype=np.int64)-1
alphabet = np.vstack((np.zeros((1,3),dtype=np.int64),labels,-labels))

def run(mask):
    A = np.zeros((t,t),dtype=np.int64)
    A[:7,:7] = core
    A[:7,7] = A[7,:7] = [(mask>>i)&1 for i in range(7)]
    optional = A.astype(bool)
    optional[:7,:7] = False
    forms = {}
    def add(M):
        g = reduce(gcd,abs(M).ravel().tolist())
        if g:
            M = M//g
        forms.setdefault(tuple(M.ravel()),M)
    def gram(G,d):
        # Y=G/d; M is a positive multiple of a lower bound for
        # 4*n^2 - 9*s+ in quadratic-form notation.
        M = 4*d*d-9*(d*A+G)**2
        M[optional] = np.minimum(M[optional],4*d*d-9*G[optional]**2)
        add(M)

    # In a balanced tripartite blow-up the exact negative part uses the
    # centered three class labels. Extend them to other types by projecting
    # their adjacency to a seed triangle; test one-row variations too.
    seeds = []
    for q in it.combinations(range(t),3):
        if not all(A[i,j] for i,j in it.combinations(q,2)):
            continue
        C = A[:,q]
        Z = C.sum(axis=1)[:,None]-3*C
        seeds.append((q,Z))
        gram(Z@Z.T,9)
    for q,Z in seeds:
        for i in set(range(t))-set(q):
            for a in alphabet:
                V = Z.copy()
                V[i] = a
                gram(V@V.T,9)

    # Also use the 3-colorable induced-subgraph interlacing bounds.
    edges = [(i,j) for i,j in p if A[i,j]]
    for c in it.product(range(4),repeat=t):
        if any(c[i] and c[i]==c[j] for i,j in edges):
            continue
        nonzero = [u for u in dict.fromkeys(c) if u]
        if nonzero != list(range(1,len(nonzero)+1)) or len(nonzero)!=3:
            continue
        if c.count(0)>3:
            continue
        keep = np.array(c)!=0
        K = np.outer(keep,keep)
        F = 4-9*A+3*A*K
        P = K*(6*np.equal.outer(c,c).astype(np.int64)-2)
        add(F)
        add(F-P)
        # With uncolored types assigned zero, the centered labels alone
        # can outperform the interlacing bound.
        V = alphabet[list(c)]
        gram(V@V.T,9)

    # Numerical factors only suggest additional *integer* Gram matrices.
    for q,Z in seeds+[((),np.zeros((t,3),dtype=np.int64))]:
        for mass in ((1,4,32) if q else (1,)):
            w = np.ones(t); w[list(q)] = mass
            v = np.sqrt(w)
            l,U = np.linalg.eigh(v[:,None]*A*v)
            for d in (4,12):
                V = np.rint(d*U*np.sqrt(np.maximum(-l,0))/v[:,None]).astype(np.int64)
                gram(V@V.T,d*d)
    mats = list(forms.values())
    # Reflection preserving the maximal mask fixes the new type. Reduce
    # the 8! order chambers to one representative per reflection orbit.
    g = next(np.array([(a-i)%7 for i in range(7)]+[7],dtype=np.int8)
             for a in range(7) if all((mask>>i&1)==(mask>>((a-i)%7)&1) for i in range(7)))
    perms = perms0[np.array([tuple(v)<tuple(g[v]) for v in perms0])]
    orig = len(perms)
    for B in mats:
        if not len(perms): break
        K = B[perms[:,:,None],perms[:,None,:]].cumsum(1).cumsum(2)
        perms = perms[~np.all(K>=0,axis=(1,2))]
    print("mask, forms, reflection-reduced chambers, unresolved before subdivision:",
          mask,len(mats),orig,len(perms),flush=True)

    # Exact simplicial subdivision for remaining chambers. Each row of R
    # is a nonnegative integer generator. Replace one or the other of a
    # pair by its sum; the union of the two new cones is the original cone.
    # Every accepted leaf has an entrywise nonnegative R M R^T.
    mats = np.stack(mats)
    scales = np.maximum(1,np.abs(mats).max(axis=(1,2)))
    leaves = splits = skipped = stuck = maxdepth = 0
    start = monotonic()
    def verify(R,depth,budget):
        nonlocal leaves,splits,maxdepth
        maxdepth = max(maxdepth,depth)
        if int(R.max())**2 * 64 * int(scales.max()) >= 2**62:
            return False
        N = (R @ mats) @ R.T
        if np.any(np.all(N>=0,axis=(1,2))):
            leaves += 1
            return True
        if depth>=13 or budget[0]<=0:
            return False
        sizes = R.sum(axis=1)
        V = N/(scales[:,None,None]*np.outer(sizes,sizes))
        # Prefer forms that already work on every ray. Split between two
        # rays involved in a negative coefficient of the selected form.
        diag = np.diagonal(V,axis1=1,axis2=2).min(axis=1)
        ix = np.argmax(V.min(axis=(1,2))+3*np.minimum(diag,0))
        M = V[ix].copy()
        np.fill_diagonal(M,np.inf)
        i,j = np.unravel_index(np.argmin(M),M.shape)
        if M[i,j]>=0:
            i = int(np.argmin(np.diag(V[ix])))
            j = int(np.argmax(np.sum(np.abs(R/R.sum(1)[:,None] -
                                             R[i]/R[i].sum()),axis=1)))
        ray = R[i]+R[j]
        ray //= reduce(gcd,ray.tolist())
        R1,R2 = R.copy(),R.copy()
        R1[i],R2[j] = ray,ray
        budget[0] -= 1
        splits += 1
        return verify(R1,depth+1,budget) and verify(R2,depth+1,budget)
    first = None
    for v in perms:
        if monotonic()-start>85:
            skipped += 1
            continue
        R = eye[v].cumsum(axis=0)
        if not verify(R,0,[70]):
            stuck += 1
            if first is None: first = v.tolist()
    print("mask, certified chambers / total (including initial test), "
          "unresolved attempted, unattempted, splits, subdivision leaves, max depth, first unresolved:",
          mask,orig-stuck-skipped,orig,stuck,skipped,splits,leaves,maxdepth,first,flush=True)

for m in (15,27):
    run(m)
```
