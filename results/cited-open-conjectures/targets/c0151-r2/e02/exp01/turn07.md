```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import itertools as it
import math
import time
from functools import lru_cache, reduce
from fractions import Fraction
import numpy as np

# Try to settle every weight vector for mask 27 AND all its submasks.
# New tests: every two-block cut, and a complete exact copositivity
# check for an individual quadratic on an order cone.
t = 8
p = list(it.combinations(range(t), 2))
core = np.array([[int((i-j)%7 not in (0,1,6)) for j in range(7)]
                 for i in range(7)], dtype=np.int64)
A = np.zeros((t,t), dtype=np.int64)
A[:7,:7] = core
A[:7,7] = A[7,:7] = [(27>>i)&1 for i in range(7)]
edges = [(i,j) for i,j in p if A[i,j]]
tri = [sum(1<<i for i in q) for q in it.combinations(range(t),3)
       if all(A[i,j] for i,j in it.combinations(q,2))]
v = np.array([[(s>>i)&1 for i in range(t)] for s in range(256)],dtype=np.int64)
indep = [not any((s>>i)&(s>>j)&1 for i,j in edges) for s in range(256)]
chi = [0]*256
for s in range(1,256):
    chi[s] = min(1+chi[s^h] for h in range(1,s+1) if s&h==h and indep[h])
assert chi[255] == 4

def sixg(s):
    if indep[s]: return 0
    if not any(s&q==q for q in tri): return 3
    return 4

# Every proper block has S <= |block|*g_r, r its maximal-template
# clique number. Check directly the independent + triangle-free
# partitions, except for subgraphs of the original seven-type core.
for s in range(1,255):
    if sixg(s)==4 and s&128:
        assert any(h&s==h and indep[h] and
                   not any((s^h)&q==q for q in tri) for h in range(256))

forms = {}
def add(F,tag):
    g = reduce(math.gcd,map(int,abs(F).ravel()),0)
    if g:
        F = F//g
        forms.setdefault(F.tobytes(),(F,tag))

add(16-27*A,"4-color density")
for h in range(1,128):
    j = 255^h
    H,J = np.outer(v[h],v[h]),np.outer(v[j],v[j])
    cross = 1-H-J
    # T=2n/3 >= a+b for a=g_h*n_h and b=g_j*n_j. Thus the
    # two-block comparator satisfies S<=T if (T-a)(T-b)>=e_cross.
    u,z = 4-sixg(h)*v[h],4-sixg(j)*v[j]
    add(np.outer(u,z)+np.outer(z,u)-36*A*cross,"cut")
    # Pinch the negative part to both blocks. Independently choose the
    # coloring or the all-weight clique upper bound within each block.
    for X in (36*(1-Fraction(1,chi[h]))*A*H,sixg(h)**2*H):
        for Y in (36*(1-Fraction(1,chi[j]))*A*J,sixg(j)**2*J):
            add(np.array(16-36*A*cross-X-Y,dtype=np.int64),"pinch")

opt = A.astype(bool)
opt[:7,:7] = False
def gram(G,d):
    F = 4*d*d-9*(d*A+G)**2
    F[opt] = np.minimum(F[opt],4*d*d-9*G[opt]**2)
    add(F,"Gram")
labs = 3*np.eye(3,dtype=np.int64)-1
alphabet = np.vstack((np.zeros((1,3),dtype=np.int64),labs,-labs))
for q in it.combinations(range(t),3):
    if not all(A[i,j] for i,j in it.combinations(q,2)): continue
    C = A[:,q]
    Z = C.sum(axis=1)[:,None]-3*C
    gram(Z@Z.T,9)
    for i in set(range(t))-set(q):
        for u in alphabet:
            V = Z.copy(); V[i] = u
            gram(V@V.T,9)
for c in it.product(range(4),repeat=t):
    labels = list(dict.fromkeys(i for i in c if i))
    if labels!=list(range(1,len(labels)+1)): continue
    if sum(c[i]!=0 and c[i]==c[j] for i,j in edges)>1: continue
    V = alphabet[list(c)]
    gram(V@V.T,9)

F = np.stack([x[0] for x in forms.values()])
tags = [x[1] for x in forms.values()]
del forms
nested = [(a,b) for b in range(1,256) for a in range(1,b+1) if a&b==a]
idx = {q:i for i,q in enumerate(nested)}
V = np.array([np.outer(v[a],v[b]).ravel() for a,b in nested],dtype=float)
# Products are integers of absolute value <= 64 max|F_ij|.
assert 64*int(abs(F).max()) < 2**27
tab = (V@F.reshape(len(F),64).T.astype(float)).astype(np.int32)
bits = [int.from_bytes(u.tobytes(),"little") for u in
        np.packbits(tab>=0,axis=1,bitorder="little")]
ab = list(it.combinations_with_replacement(range(t),2))
I,J = np.array(ab).T
di = [ab.index((i,i)) for i in range(t)]
upper = (1<<len(F))-1
refl = [(4-i)%7 for i in range(7)]+[7]
assert all(A[i,j]==A[refl[i],refl[j]] for i,j in p)
pending = []
for perm in it.permutations(range(t)):
    if perm>tuple(refl[i] for i in perm): continue
    pref = np.bitwise_or.accumulate([1<<i for i in perm]).tolist()
    rows = [idx[pref[i],pref[j]] for i,j in ab]
    ok = upper
    for r in rows:
        ok &= bits[r]
        if not ok: break
    if not ok: pending.append((perm,rows))
print("forms, chambers, not certified entrywise:",len(F),20160,len(pending),flush=True)

def positive_solution(K):
    # Is there a strictly positive solution of Kx=-1 with K nonsingular?
    n=len(K)
    B=[list(row)+[-1] for row in K]
    for j in range(n):
        k=next((k for k in range(j,n) if B[k][j]),None)
        if k is None: return False
        B[j],B[k]=B[k],B[j]
        for k in range(j+1,n):
            a,b=B[j][j],B[k][j]
            if not b: continue
            g=math.gcd(a,b)
            row=[(a//g)*u-(b//g)*z for u,z in zip(B[k],B[j])]
            g=reduce(math.gcd,row,0)
            B[k]=[u//g for u in row] if g>1 else row
    x=[Fraction(0)]*n
    for j in reversed(range(n)):
        x[j]=(B[j][-1]-sum((B[j][k]*x[k] for k in range(j+1,n)),Fraction(0)))/B[j][j]
        if x[j]<=0: return False
    return True

@lru_cache(maxsize=90000)
def copos(K):
    # If a negative minimum on sum x_i=1 is not on any facet, then
    # Kx=c*1 at an interior minimizer, c<0. A singular K would have
    # a null direction orthogonal to 1, reaching a facet at equal value.
    n=len(K)
    d=[K[i][i] for i in range(n)]
    if min(d)<0: return False
    neg=[sum(x<0 for x in row) for row in K]
    if not any(neg): return True
    def omit(i):
        return tuple(tuple(u for j,u in enumerate(row) if j!=i)
                     for k,row in enumerate(K) if k!=i)
    if min(neg)==0: return copos(omit(neg.index(0)))
    for i in range(n):
        for j in range(i):
            u=K[i][j]
            if u<0 and u*u>d[i]*d[j]: return False
    for i in range(n):
        if neg[i]==n-1:
            # The unconstrained minimizing pivot coordinate is nonnegative.
            S=tuple(tuple(d[i]*K[k][j]-K[k][i]*K[i][j]
                          for j in range(n) if j!=i) for k in range(n) if k!=i)
            g=reduce(math.gcd,(u for row in S for u in row),0)
            return copos(tuple(tuple(u//g for u in row) for row in S) if g>1 else S)
    for i in range(n):
        for j in range(i):
            u=K[i][j]
            if u>0 and u*u>=d[i]*d[j]:
                # Along a mixed-sign direction in these two coordinates
                # the quadratic is concave, so one endpoint is no worse.
                return copos(omit(i)) and copos(omit(j))
    if positive_solution(K): return False
    return all(copos(omit(i)) for i in range(n))

def candidates(a):
    keep=np.flatnonzero((a[di]>=0).all(axis=0))
    if not len(keep): return []
    x=a[:,keep].astype(np.int64)
    d=x[di]
    prod=d[I]*d[J]
    ok=~((x<0)&(x*x>prod)).any(axis=0)
    x,keep=x[:,ok],keep[ok]
    if not len(keep): return []
    qual=(x<0).sum(axis=0)-x.min(axis=0)/np.maximum(1,abs(x).max(axis=0))
    return keep[np.argsort(qual)]
deadline=time.monotonic()+210
count={}
unresolved=[]
skipped=0
for perm,rows in pending:
    if time.monotonic()>deadline:
        skipped+=1
        continue
    a=tab[rows]
    for e in candidates(a):
        K=np.zeros((t,t),dtype=np.int64)
        K[I,J]=K[J,I]=a[:,e]
        if copos(tuple(map(tuple,K.tolist()))):
            count[tags[e]]=count.get(tags[e],0)+1
            break
    else:
        unresolved.append(perm)
print("new exact copositivity certificates:",count,
      "total certified:",20160-skipped-len(unresolved),
      "unresolved attempted:",len(unresolved),"skipped:",skipped,
      "first unresolved:",unresolved[:1],flush=True)
```
