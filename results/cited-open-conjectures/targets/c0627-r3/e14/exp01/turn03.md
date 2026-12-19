```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from math import comb
import numpy as np

def digits(n,r):
    return (np.arange(n)[:,None] // (3**np.arange(r)) % 3).astype(np.int16)

P = digits(9,2)
gl = [tuple(((P @ [[a,b],[c,d]] % 3) @ [1,3]).tolist())
      for a,b,c,d in product(range(3),repeat=4) if (a*d-b*c)%3]

def reps(m):
    seen = set()
    for t in combinations_with_replacement(range(9),m):
        if t in seen:
            continue
        A = P[list(t)]
        if np.any(A.sum(axis=0)%3) or min(np.count_nonzero((A@P[1:].T)%3,axis=0)) < 4:
            continue
        seen.update(tuple(sorted(p[i] for i in t)) for p in gl)
        yield t

def sites(t):
    m = len(t)
    A = P[list(t)].T
    for i,j in combinations(range(m),2):
        a,b = A[0,[i,j]]
        c,d = A[1,[i,j]]
        det = (a*d-b*c)%3
        if det:
            break
    rest = [k for k in range(m) if k not in (i,j)]
    F = np.vstack((np.zeros((1,m-3),np.int16),np.eye(m-3,dtype=np.int16)))
    D = np.empty((m,m-3),np.int16)
    D[rest] = F
    D[[i,j]] = (-det*np.array([[d,-b],[-c,a]]) @ A[:,rest] @ F)%3
    assert not np.any(A@D%3)
    return D

n = 729
V = digits(n,6)
pw = 3**np.arange(6)
neg = ((-V%3)@pw).astype(np.int16)
add = np.zeros((n,n),np.int16)
for j in range(6):
    add += (pw[j]*((V[:,j,None]+V[:,j])%3)).astype(np.int16)

# Doubles span W of dimension six inside rank seven. For a profile p of
# singleton residues modulo W, B[p,t] is a certified lower bound on
# distinct sums of 21-t singletons lying in W. In one partially selected
# fibre, fix all but one selected (or omitted) term and vary that term.
def bounds(s):
    prof, rows = [], []
    for a in range(s+1):
        for b in range(s-a+1):
            p = (a,b,s-a-b)
            if p[1] > p[2]:   # invert the quotient coordinate
                continue
            row = [0]*21
            for u in product(*(range(v+1) for v in p)):
                t = 21-sum(u)
                if t>20 or (u[1]+2*u[2])%3:
                    continue
                q = max([1]+[1+max(k,v-k) for k,v in zip(u,p) if 0<k<v])
                row[t] = max(row[t],q)
            prof.append(p)
            rows.append(row)
    return prof,np.asarray(rows,dtype=np.int16)

B = {s:bounds(s) for s in (13,15)}
fail_full = Counter()
fail = Counter()
res_profiles = {s:Counter() for s in B}
samples = {s:[] for s in B}
hists = [Counter() for _ in range(11)]
ncases = 0

for idx,t in enumerate(reps(9)):
    D = (sites(t)@pw).astype(np.int16)
    legal = np.ones(n,bool)
    legal[D] = False
    i,j = np.triu_indices(9,1)
    legal[neg[add[D[i],D[j]]]] = False
    Z = np.flatnonzero(legal)

    # Exact indexed group-ring DP for the doubled seed and each legal
    # doubled tenth site. Complementation supplies degrees 11 through 20.
    f = np.zeros((11,n),np.int32)
    f[0,0] = 1
    for d in np.repeat(D,2):
        shift = add[neg[d]]
        f[1:] += f[:-1][:,shift]
    assert all(int(f[k].sum())==comb(18,k) for k in range(11))
    minus,plus = add[neg[Z]],add[Z]
    H = np.zeros((len(Z),21),np.int16)
    for k in range(11):
        layer = np.broadcast_to(f[k],minus.shape).copy()
        if k>=1:
            layer += 2*f[k-1,minus]
        if k>=2:
            layer += f[k-2,plus]
        assert np.all(layer.sum(axis=1)==comb(20,k))
        h = np.count_nonzero(layer==0,axis=1)
        H[:,k] = H[:,20-k] = h
        hists[k].update(map(int,h))
    ncases += len(Z)
    for s,(profiles,rows) in B.items():
        fullmiss = ~np.any((H[:,None,:]==0)&(rows[None,:,:]>0),axis=2)
        misses = ~np.any(H[:,None,:]<rows[None,:,:],axis=2)
        fail_full[s] += int(fullmiss.sum())
        fail[s] += int(misses.sum())
        for p,k in zip(profiles,misses.sum(axis=0)):
            if k:
                res_profiles[s][p] += int(k)
        if len(samples[s])<5:
            for iz,ip in np.argwhere(misses)[:5-len(samples[s])]:
                samples[s].append((idx,int(Z[iz]),profiles[ip],H[iz,6:15].tolist()))

assert idx+1==56 and ncases==38336
print("Spanning six-dimensional ten-site cases:",ncases)
for k in range(6,11):
    print("double layer",k,"and",20-k,"full cases, worst hole count:",
          hists[k][0],max(hists[k]))
for s,(profiles,_) in B.items():
    print("singles, quotient profiles, D-profile tests, misses with full layers only,",
          "misses after distinct-sum bound:",s,len(profiles),len(profiles)*ncases,
          fail_full[s],fail[s])
    print("unresolved profile frequencies:",res_profiles[s].most_common(20))
    print("example residuals (seed, tenth site, profile, holes t=6..14):",samples[s])
```
