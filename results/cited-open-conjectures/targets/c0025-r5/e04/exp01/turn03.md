```python
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[v] = "1"
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
from tempfile import mkdtemp
import random
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

out = Path(mkdtemp(prefix="co1-residues-", dir="."))
print("Artifact directory:", out, flush=True)
I = tuple(range(24))
E = np.eye(24, dtype=np.int32)
ALL = (1 << 24) - 1
def perm(*cycles):
    p = list(I)
    for c in cycles:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i-1] = j-1
    return tuple(p)
gens = [perm(tuple(range(1,24))),
        perm((3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)),
        perm((1,24),(2,23),(3,12),(4,16),(5,18),(6,10),(7,20),(8,14),(9,21),(11,17),(13,22),(15,19))]
def pmask(x,p):
    return sum(1 << p[i] for i in I if x >> i & 1)
def bits(x):
    return np.array([x >> i & 1 for i in I], dtype=np.int32)
for exps in [(0,1,5,6,7,9,11),(0,2,4,5,6,10,11)]:
    poly = sum(1 << j for j in exps)
    cb = [(poly << j) | (1 << 23) for j in range(12)]
    code = [0]
    for v in cb:
        code += [x ^ v for x in code]
    cs = set(code)
    if all(pmask(x,p) in cs for x in cb for p in gens):
        break
else:
    raise ValueError("wrong code")
octads = [x for x in code if x.bit_count() == 8]
tetrads = [15] + [x ^ 15 for x in octads if x & 15 == 15]
assert len(tetrads) == 6 and sum(tetrads) == ALL
T = np.array([[i for i in I if t >> i & 1] for t in tetrads])
X = 2*E.copy()
for ix in T:
    X[np.ix_(ix, ix)] -= 1
X[T[0]] *= -1
u = np.ones(24,dtype=np.int32); u[0] = -3
dd = 4*E.copy(); dd[-1,:-1] = -4; dd[-1,-1] = 8
bm = hermite_normal_form(Matrix(np.column_stack([dd]+[2*bits(x) for x in cb]+[u])))
B = np.array(bm,dtype=np.int32); J = np.array(8*bm.inv(),dtype=np.int32)
assert np.array_equal(J@B,8*E) and not np.any((J@X@B)%16)
assert np.array_equal(X.T@X,4*E)
gram = B.T@B//8
pol = [sum(1<<j for j in I if gram[i,j]&1) for i in I]
diag = sum(1<<i for i in I if gram[i,i]//2&1)
def polar(x):
    r = 0
    while x:
        b=x&-x; r ^= pol[b.bit_length()-1]; x-=b
    return r
def quad(x):
    r=(diag&x).bit_count()
    while x:
        b=x&-x; x-=b; r+=(pol[b.bit_length()-1]&x).bit_count()
    return r%2
def binary(R):
    m=J@R@B
    assert not np.any(m%64)
    A=m//64-E
    piv={}; ker=[]
    for j in I:
        x=sum(1<<i for i in I if A[i,j]&1); t=1<<j
        while x and x.bit_length() in piv:
            y,s=piv[x.bit_length()]; x^=y; t^=s
        if x: piv[x.bit_length()]=x,t
        else: ker.append(t)
    d=len(ker); gs=1
    while ker:
        x=ker.pop(); px=polar(x)
        k=next((k for k,y in enumerate(ker) if (px&y).bit_count()%2),None)
        if k is None:
            gs*=0 if quad(x) else 2
        else:
            y=ker.pop(k); py=polar(y)
            gs*= -2 if quad(x) and quad(y) else 2
            ker=[t^(x if (py&t).bit_count()%2 else 0)
                   ^(y if (px&t).bit_count()%2 else 0) for t in ker]
    return d,((1<<d)-gs)//2

V=np.zeros((98280,24),dtype=np.int8); k=0
for i,j in combinations(I,2):
    for e in (-4,4):
        V[k,i]=4; V[k,j]=e; k+=1
for x in octads:
    ids=[i for i in I if x>>i&1]
    for t in range(0,256,2):
        if t.bit_count()%2==0:
            V[k,ids]=[-2 if t>>j&1 else 2 for j in range(8)]; k+=1
signs=np.array([1-2*bits(s) for s in sorted({min(x,x^ALL) for x in code})])
for e in signs:
    V[k:k+24]=e
    for j in I: V[k+j,j]=-3*e[j]
    k+=24
assert k==len(V)
np.savez_compressed(out/"lattice.npz",B=B,J=J,V=V,X=X,gens=gens,signs=signs)
V32=V.astype(np.int32)
probe=np.random.default_rng(98).integers(-1000,1001,24,dtype=np.int32)
def counts(R):
    d,f3=binary(R); f2=0
    for s in (1,-1):
        m=R-8*s*E
        v=V32[V32@(m.T@probe)==0]
        f2+=int(np.sum(np.all(v@m.T==0,axis=1)))
    f4=(1<<d)-1-f2-f3
    assert f4>=0
    return f2,f3,f4

# Every representative is an exact Leech isometry. Sampling is only
# for discovery; completeness will require an exact mass identity.
rng=random.Random(46771)
p=I; R=8*E.copy()
records={}; data=[]
for it in range(16000):
    for _ in range(9):
        q=rng.choice(gens); p=tuple(p[i] for i in q)
    R=R[list(p)]*signs[rng.randrange(2048),:,None]
    R=(X@R)//2
    P=[8*E]; traces=[24]
    while True:
        S=P[-1]@R//8
        tr=int(np.trace(S))//8
        if abs(tr)==24: break
        P.append(S); traces.append(tr)
        assert len(P)<=120
    n=len(P)
    if tr<0: traces+= [-v for v in traces]
    r=len(traces)
    for a in range(1,n+1):
        if n%a: continue
        order=n//a
        tt=tuple(traces[(j*a)%r] for j in range(1,25))
        neg=tuple((-x if j%2==0 else x) for j,x in enumerate(tt))
        key=(order,max(tt,neg))
        if key in records: continue
        S=(P[a] if a<n else 8*E)
        if a<n and tt<neg: S=-S
        f=counts(S)
        idx=len(data); records[key]=idx; data.append((order,S.copy(),f))
        if not f[2] and (f[0] or f[1]):
            print("non-frame, fixes vectors: id",idx,"projective order",order,
                  "fix",f,"traces",key[1][:8],flush=True)

orders=np.array([x[0] for x in data])
mats=np.array([x[1] for x in data])
fix=np.array([x[2] for x in data])
np.savez_compressed(out/"reps.npz",orders=orders,mats=mats,fix=fix)
print("Spectral signatures found:",len(data))
print("Non-frame signatures by order and fixed counts:",
      sorted((int(o),tuple(map(int,f))) for o,f in zip(orders,fix) if f[2]==0))
```
