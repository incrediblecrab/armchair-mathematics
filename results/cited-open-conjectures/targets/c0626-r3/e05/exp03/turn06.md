```python
import itertools as it
import os, pickle, tempfile
from collections import Counter
import numpy as np

with open("/home/runner/work/_temp/w/egz_tripobs__ywr_u7d.pkl","rb") as f:
    cores = pickle.load(f)[21]

# On <=14 occupied cells, 89 terms and 21 triples leave 26 residues.
# Relative to remainder 2 on every occupied cell there are at most two
# unit deficits. Test all placements of those deficits on the heavy core,
# WITHOUT using any of the light cells.
A = np.zeros((6,24),dtype=np.int16)
for h in range(24):
    j,i = divmod(h,4)
    A[0,h] = 1
    A[1+i//2,h] = 1-2*(i%2)
    A[3+j//2,h] = 1-2*(j%2)

def usages(c):
    x = np.array([(v//3**i)%3 for v in c for i in range(4)],dtype=np.int16)
    C = sorted(np.flatnonzero(x),key=lambda j:-int(x[j]))
    q = x[C]
    B = A[:,C].copy()%9
    piv = []
    for j in range(len(C)):
        k = len(piv)
        nz = np.flatnonzero(B[k:,j]%3)
        if not len(nz): continue
        v = k+int(nz[0])
        B[[k,v]] = B[[v,k]]
        B[k] = (pow(int(B[k,j]),-1,9)*B[k])%9
        g = B[:,j].copy()
        g[k] = 0
        B = (B - g[:,None]*B[k])%9
        piv.append(j)
    free = sorted(set(range(len(C)))-set(piv))
    d = len(free)
    bases = 3*q[free].astype(np.int64)+3
    strides = np.cumprod(np.r_[1,bases[:-1]])
    Y,S = [],[]
    for start in range(0,int(np.prod(bases)),40000):
        ix = np.arange(start,min(start+40000,int(np.prod(bases))))
        U = ((ix[:,None]//strides)%bases).astype(np.int16)
        P = (-U @ B[:len(piv),free].T)%9
        ok = (U.sum(axis=1)+P.sum(axis=1)==45)&(P<=3*q[piv]+2).all(axis=1)
        if len(piv)<6:
            ok &= ((U @ B[len(piv):,free].T)%9==0).all(axis=1)
        y = np.empty((int(ok.sum()),len(C)),dtype=np.int16)
        y[:,free],y[:,piv] = U[ok],P[ok]
        assert not np.any((y@A[:,C].T)%9)
        Y.append(y-3*q)
        S.append((U[ok]%3)@(3**np.arange(d)))
    return C,np.concatenate(Y),np.concatenate(S),d

neg = np.array([(-t)%3+3*((-(t//3))%3) for t in range(9)])
add = np.array([[(t%3+s%3)%3+3*((t//3+s//3)%3) for s in range(9)]
                for t in range(9)])
def blocks(Ymask,ix,d):
    G = np.zeros(3**d,dtype=bool)
    ids = np.unique(ix[Ymask])
    if not len(ids): return False
    if ids[0]==0: return True
    p = 3**np.arange(d)
    idsneg = ((-(ids[:,None]//p))%3)@p
    G[ids] = G[idsneg] = True
    # A tag map K->F3^2 up to target GL(2,3); its first nonzero
    # basis image is 1, its first independent one is 3 (base-3 codes).
    # At depth j, (u,1,0,...) forbids the next basis image -map(u).
    cuts = [np.flatnonzero(G[n:2*n]) for n in p]
    def escape(j,rank,val):
        if j==d: return True
        forbidden = np.zeros(9,dtype=bool)
        forbidden[neg[val[cuts[j]]]] = True
        for t in range((2,4,9)[rank]):
            if forbidden[t]: continue
            nr = max(rank,2 if t>=3 else int(t!=0))
            if escape(j+1,nr,np.concatenate((val,add[val,t],add[val,neg[t]]))):
                return True
        return False
    return not escape(0,0,np.zeros(1,dtype=np.int8))

stats = Counter()
misses = []
for ci,c in enumerate(cores):
    C,Y,ix,d = usages(c)
    m = len(C)
    stats["cores"] += 1
    if blocks((Y<=0).all(axis=1),ix,d):
        stats["blocked_with_no_remainders"] += 1
        continue
    common = blocks((Y<=1).all(axis=1),ix,d)
    stats["blocked_with_remainder_1" if common else "not_blocked_with_remainder_1"] += 1
    for i,j in it.combinations_with_replacement(range(m),2):
        if i!=j and common: continue
        mask = (Y[:,i]<=0) if i==j else ((Y[:,i]<=1)&(Y[:,j]<=1))
        if not blocks(mask,ix,d):
            misses.append((c,int(C[i]),int(C[j])))
    if ci%25==0:
        print("through core",ci+1,"unblocked deficit placements",len(misses),flush=True)
print("core sieve:",dict(stats))
print("unblocked placements of two deficits on heavy cells:",len(misses),
      "distinct cores:",len({c for c,i,j in misses}))
print("first unblocked:",misses[:10])
if misses:
    fd,name = tempfile.mkstemp(prefix="egz_deficits_",suffix=".pkl",dir=".")
    with os.fdopen(fd,"wb") as f:
        pickle.dump(misses,f)
    print("continuation file:",name)
```
