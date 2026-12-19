```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import itertools as it
import math
import time
from functools import reduce
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

# A partial clone need not increase s+ when completed. Instead transfer
# the *upper bound* 9s+ <= 18m - 6m_H, which IS monotone in the edges
# for a fixed 3-colorable induced vertex set H.
t = 8
p = list(it.combinations(range(t), 2))
core = np.array([[int((i-j)%7 not in (0,1,6)) for j in range(7)]
                 for i in range(7)], dtype=np.int64)
tri = [sum(1<<i for i in q) for q in it.combinations(range(7),3)
       if all(core[i,j] for i,j in it.combinations(q,2))]
allowed = [m for m in range(128) if all(m&q != q for q in tri)]
N = [sum(int(a)<<i for i,a in enumerate(row)) for row in core]
clones = [m for m in allowed if any(m&v==m for v in N)]
def orbit(m):
    return {sum(1<<((d*i+a)%7) for i in range(7) if m>>i&1)
            for d in (-1,1) for a in range(7)}
other = sorted({min(orbit(m)) for m in set(allowed)-set(clones)})
# On the completed clone, merge its bag with its prototype. Remove a
# smallest merged bag of size b to get H. Write Y=n-7b. In the merged
# template m <= 14b^2+4bY+Y^2/3, and m-m_H <= b(4b+Y). Thus
# 4n^2-9s+ >= 4n^2-12m-6(m-m_H) >= 2b(n-5b), also before completion.
import sympy as sp
b,Y = sp.symbols("b Y")
gap = sp.expand(4*(7*b+Y)**2-12*(14*b*b+4*b*Y+Y**2/3)-6*b*(4*b+Y))
assert sp.expand(gap-2*b*(7*b+Y-5*b))==0
print("all-weight partial-clone certificates:", len(clones), "/", len(allowed),
      "other orbit reps:", [(m,len(orbit(m))) for m in other],
      "clone gap in b,Y:",gap,flush=True)

# For the only remaining maximal mask try simultaneous certificates for
# ALL its submasks and ALL positive weights, without eigenvalue rounding.
m = 27
assert all(any(v&h==v for h in orbit(m)) for v in set(allowed)-set(clones))
A = np.zeros((t,t),dtype=np.int64)
A[:7,:7] = core
A[:7,7] = A[7,:7] = [(m>>i)&1 for i in range(7)]
edges = [(i,j) for i,j in p if A[i,j]]
forms = {}
def add(F):
    F = np.asarray(F,dtype=np.int64)
    g = reduce(math.gcd, map(int,abs(F).ravel()))
    if g:
        F = F//g
        forms.setdefault(F.tobytes(),F)

# Partition into induced blocks and pinch the negative squared energy.
# For k colors the block contributes at least 2m_block/k to s-.
vs = np.array([[(s>>i)&1 for i in range(t)] for s in range(256)],dtype=np.int64)
chi = [0]*256
for s in range(1,256):
    chi[s] = min(1+chi[s^h] for h in range(1,s+1)
                 if h&s==h and not any((h>>i&1) and (h>>j&1) for i,j in edges))
for s in range(128):
    F = 12*(4-9*A)
    for h in (s,255^s):
        if chi[h]:
            F = F+(108//chi[h])*A*np.outer(vs[h],vs[h])
    add(F)

# Trial negative Gram matrices on 0,1,2,3 labeled vertices (0 means
# zero row). Their off-diagonal entries are >= -1/3, so ||A+Gram||^2
# is edge-monotone; every resulting bound applies before edge completion.
for c in it.product(range(4),repeat=t):
    labs = list(dict.fromkeys(u for u in c if u))
    if labs != list(range(1,len(labs)+1)): continue
    bad = sum(c[i]!=0 and c[i]==c[j] for i,j in edges)
    if bad>2: continue
    h = np.array(c)!=0
    K = np.outer(h,h)
    G = K*(3*np.equal.outer(c,c).astype(np.int64)-1)
    add(4-(3*A+G)**2)
    if not bad:
        F = 4-9*A+3*A*K
        P = K*(6*np.equal.outer(c,c).astype(np.int64)-2)
        add(F-P)
        add(2*F-P)
        add(4-9*A*(1-K)-4*K)

# Include other PSD Gram tests; at an optional edge take the worse endpoint.
opt = A.astype(bool)
opt[:7,:7] = False
def gram(G,d):
    F = 4*d*d-9*(d*A+G)**2
    F[opt] = np.minimum(F[opt],4*d*d-9*G[opt]**2)
    add(F)
for q in it.combinations(range(8),3):
    if not all(A[i,j] for i,j in it.combinations(q,2)): continue
    C = A[:,q]
    Z = C.sum(axis=1)[:,None]-3*C
    gram(Z@Z.T,9)
    for i in set(range(8))-set(q):
        for row in [[0,0,0],*[list(sign*(3*np.eye(3,dtype=int)[j]-1))
                              for sign in (-1,1) for j in range(3)]]:
            V = Z.copy(); V[i] = row
            gram(V@V.T,9)

F = np.stack(list(forms.values()))
# For each pair of nested nonempty subsets store all integer cross terms.
# Evaluation uses float64 dot products of small integers, exactly representable.
assert 64*int(np.abs(F).max())<2**31
nested = [(s,h) for h in range(1,256) for s in range(1,h+1) if s&h==s]
idx = {q:i for i,q in enumerate(nested)}
V = np.array([np.outer(vs[s],vs[h]).ravel() for s,h in nested],dtype=float)
fmat = F.reshape(len(F),64).T.astype(float)
tab = np.empty((len(nested),len(F)),dtype=np.int32)
bit = []
for j in range(0,len(nested),64):
    tmp = (V[j:j+64] @ fmat).astype(np.int32)
    tab[j:j+len(tmp)] = tmp
    bit.extend(int.from_bytes(x.tobytes(),'little')
               for x in np.packbits(tmp>=0,axis=1,bitorder='little'))
ab = list(it.combinations_with_replacement(range(t),2))
diagidx = [k for k,(i,j) in enumerate(ab) if i==j]
refl = [(4-i)%7 for i in range(7)]+[7]
assert all(A[i,j]==A[refl[i],refl[j]] for i,j in p)
pending = []
for perm in it.permutations(range(t)):
    if perm>tuple(refl[i] for i in perm): continue
    pref = np.bitwise_or.accumulate([1<<i for i in perm]).tolist()
    rows = [idx[pref[i],pref[j]] for i,j in ab]
    ok = (1<<len(F))-1
    for r in rows:
        ok &= bit[r]
        if not ok: break
    if not ok: pending.append((perm,rows))
print("max-mask forms, reflection-reduced chambers, failures of direct coefficient test:",
      len(F),20160,len(pending),flush=True)

def eliminate(K):
    # Drop favorable entries incident with a pivot and complete its square.
    # Python-integer Schur complements avoid any eigenvalue sign tolerances.
    K = np.array(K,dtype=object)
    while len(K):
        d = K.diagonal()
        if min(d)<0: return False
        neg = (K<0).sum(axis=1)
        if max(neg)==0: return True
        if any(di==0 and ni>0 for di,ni in zip(d,neg)): return False
        i = min(range(len(K)),key=lambda i:(int(neg[i]),-int(d[i])))
        keep = np.arange(len(K))!=i
        M = K[np.ix_(keep,keep)]
        if neg[i]:
            v = np.minimum(K[i,keep],0)
            M = d[i]*M-np.outer(v,v)
            g = reduce(math.gcd, map(int,abs(M).ravel()),0)
            if g>1: M //= g
        K = M
    return True

def mixture(values):
    # A nonnegative linear combination of sufficient lower bounds may
    # certify a chamber even if none passes the coefficient test alone.
    norm = np.maximum(1,np.abs(values).max(axis=0))
    M = values/norm
    quality = np.min(M,axis=0)+3*np.minimum(0,M[diagidx].min(axis=0))
    best = np.argsort(-quality)[:100]
    # Add specialists for each troublesome constraint.
    pool = np.unique(np.r_[best,np.argmax(M+quality[None,:],axis=1)])
    P = M[:,pool]
    k = len(pool)
    r = linprog(np.r_[np.zeros(k),-1.],A_ub=np.c_[-P,np.ones(len(P))],
                b_ub=np.zeros(len(P)),A_eq=np.r_[np.ones(k),0.][None,:],
                b_eq=[1.],bounds=[(0,None)]*k+[(None,None)],method="highs")
    if not r.success or r.x[-1]<-1e-8: return False
    x = r.x[:k]/norm[pool]
    ix = np.flatnonzero(x>1e-12*x.max())
    x = x[ix]/max(x[ix])
    mat = values[:,pool[ix]].astype(np.int64)
    for den in (1000,10**6,10**10):
        w = np.rint(den*x).astype(np.int64)
        if w.sum() and int(np.abs(mat).max())*int(w.sum())<2**62 and min(mat@w)>=0:
            return True
    z = [Fraction(float(a)).limit_denominator(10000) for a in x]
    g = math.lcm(*(f.denominator for f in z))
    ints = [int(f*g) for f in z]
    return min(mat.astype(object)@np.array(ints,dtype=object))>=0

start = time.monotonic()
counts = dict(elimination=0,mixture=0,unresolved=0,skipped=0)
first = None
I,J = np.array(ab).T
for perm,rows in pending:
    if time.monotonic()-start>210:
        counts["skipped"]+=1
        continue
    v = tab[rows]
    ix = np.flatnonzero((v[diagidx]>=0).all(axis=0))
    done = False
    if len(ix):
        norms = np.maximum(1,np.abs(v[:,ix]).max(axis=0))
        order = np.argsort(-(v[:,ix]/norms).min(axis=0))
        for a in ix[order[:24]]:
            K = np.empty((t,t),dtype=np.int64)
            K[I,J] = K[J,I] = v[:,a]
            if eliminate(K):
                counts["elimination"]+=1
                done=True
                break
    if not done:
        if mixture(v):
            counts["mixture"]+=1
        else:
            counts["unresolved"]+=1
            if first is None: first=perm
print("remaining-chamber outcomes:",counts,
      "total certified:",20160-counts["unresolved"]-counts["skipped"],
      "first unresolved order:",first,flush=True)
```
