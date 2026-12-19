```python
from itertools import product, combinations
from math import comb
from collections import Counter
import numpy as np

def grid(q, r):
    return np.array(list(product(range(q), repeat=r)), dtype=np.int16)

def encode(x, q):
    return (x % q) @ (q ** np.arange(x.shape[-1]-1, -1, -1, dtype=np.int64))

def body_table(q, X, A, F, B, L):
    # At sum x the standard-basis counts are forced to be exactly x.
    D = np.zeros((len(X), L+1), dtype=np.int64)
    ok = np.flatnonzero((X <= A).all(axis=1) & (X.sum(axis=1) <= L))
    w = np.ones(len(ok), dtype=np.int64)
    for j, a in enumerate(A):
        w *= np.array([comb(a,i) for i in range(a+1)])[X[ok,j]]
    D[ok, X[ok].sum(axis=1)] = w
    for f, b in zip(F, B):
        perm = encode(X-f, q)
        for _ in range(b):
            D[:,1:] += D[perm,:-1]
    return D

def ternary_split():
    q,r,L = 3,4,12
    X = grid(q,r)
    shifts = np.column_stack((grid(q,3), np.zeros(27,dtype=np.int16)))
    pairs = list(combinations(range(r), 2))
    E = np.eye(r,dtype=np.int16)
    core_min = None
    tail_min = None
    n = body_bad = core_bad = tail_bad = 0
    first = None
    for signs in product((1,-1), repeat=r):
        for ds in product(range(q),repeat=len(pairs)):
            F = np.diag(signs)
            for (i,j), d in zip(pairs,ds):
                F[j,i] = d
            D = body_table(q,X,[2]*r,F,[2,2,2,1],L)
            body_bad += int(D[0,L] == 0)
            h = np.stack([a*E.sum(0) + b*(F.sum(0)-shifts) + c*(F[-1]+shifts)
                          for a,b,c in product(range(2),repeat=3)])
            ell = np.array([sum(v) for v in product(range(2),repeat=3)])
            V = D[encode(-h,q), (L-ell)[:,None]].sum(axis=0)
            n += len(V)
            i = int(V.argmin())
            label = (signs,ds,shifts[i].tolist())
            if core_min is None or V[i] < core_min[0]:
                core_min = (int(V[i]),label)
            for i in np.flatnonzero(V == 0):
                core_bad += 1
                H = h[:,i,:]
                lengths = L-ell
                # Four indexed choices from the tail (w,-w), including w=0.
                M = (D[encode(-H,q),lengths-2].sum()
                     + D[encode(-H[:,None,:]-X,q),(lengths-1)[:,None]].sum(0)
                     + D[encode(-H[:,None,:]+X,q),(lengths-1)[:,None]].sum(0))
                j = int(M.argmin())
                lbl = (signs,ds,shifts[i].tolist(),X[j].tolist())
                if tail_min is None or M[j] < tail_min[0]:
                    tail_min = (int(M[j]),lbl)
                tail_bad += int((M == 0).sum())
                if M[j] == 0 and first is None:
                    first = (lbl,F.tolist(),H.tolist())
    print("r4 q3: F with dead body",body_bad,"split cores",n,
          "dead cores",core_bad,"core min",core_min,
          "full cases including every opposite tail",n*len(X),
          "full failures",tail_bad,"min indexed N12 among dead-core extensions",tail_min,
          "first failure",first,flush=True)

def dyadic_spike():
    q,r,L = 4,5,20
    A,B = [2,3,3,3,3],[3,3,3,3,2]
    X = grid(q,r)
    pairs = list(combinations(range(r),2))
    powers = q**np.arange(len(pairs),dtype=np.int64)
    bs = sorted((b for b in product(*(range(v+1) for v in B))
                 if 0 <= L-sum(b) <= sum(A)),
                key=lambda b:(sum((2*x-q)**2 for x in b),-sum(b),b))
    unresolved = failures = 0
    best = first = None
    first_needed = Counter()
    for lo in range(0,q**len(pairs),4096):
        codes = np.arange(lo,lo+4096)
        digits = (codes[:,None]//powers)%q
        Fs = np.zeros((len(codes),r,r),dtype=np.int16)
        for i in range(r):
            Fs[:,i,i] = -1
        for j,(i,k) in enumerate(pairs):
            Fs[:,k,i] = digits[:,j]
        ids = np.arange(len(codes))
        active = Fs
        for b in bs:
            t = np.zeros((len(ids),r),dtype=np.int16)
            for j,d in enumerate(b):
                if d:
                    t += d*active[:,j,:]
            c = (-t)%q
            hit = (c.sum(1) == L-sum(b)) & (c[:,0] <= A[0])
            if hit.any():
                ids = ids[~hit]
                if not len(ids):
                    break
                active = Fs[ids]
        for j in ids:
            unresolved += 1
            D = body_table(q,X,A,Fs[j],B,L)
            assert D[0,L] == 0
            counts = np.stack([comb(7,h)*D[encode(-h*X,q),L-h] for h in range(8)])
            N = counts.sum(axis=0)
            k = int(N.argmin())
            lbl = (int(codes[j]),digits[j].tolist(),X[k].tolist())
            if best is None or N[k] < best[0]:
                best = (int(N[k]),lbl,counts[:,k].tolist())
            if N[k] == 0 and first is None:
                first = (lbl,Fs[j].tolist(),A,B)
            failures += int((N == 0).sum())
            first_needed.update(np.argmax(counts[:,N>0]>0,axis=0).tolist())
    print("r5 q4: unresolved bodies",unresolved,"tested spikes per such body",len(X),
          "all (F,spike) cases",q**len(pairs)*len(X),"full failures",failures,
          "first sufficient spike count among unresolved bodies",sorted(first_needed.items()),
          "min indexed N20 among unresolved-body extensions",best,"first failure",first,flush=True)

ternary_split()
dyadic_spike()
```
