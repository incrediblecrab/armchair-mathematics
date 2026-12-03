```python
from functools import lru_cache
from itertools import product
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Pencil-conditioned complete-enumerator test. After marking a triple, the
# 27 residual terms allow only binary zero-word weights 0,9,18,27. Test every
# forbidden weight separately in each admissible vector of three layer sizes.
start = monotonic()
def comps(n):
    return [(n-i-j,i,j) for i in range(n+1) for j in range(n-i+1)]

@lru_cache(None)
def profiles(n):
    return sorted({tuple(sorted(x)) for x in comps(n) if (x[1]-x[2])%3 == 0})

@lru_cache(None)
def chars(x):
    n = sum(x)
    u = np.zeros(n+1,np.int64); w = u.copy(); u[0] = 1
    for j,k in enumerate(x):
        for _ in range(k):
            a,b = ((u,w),(-w,u-w),(w-u,-u))[j]
            U,W = u.copy(),w.copy()
            U[1:] += a[:-1]; W[1:] += b[:-1]
            u,w = U,W
    return np.stack((u,w),axis=-1)

@lru_cache(None)
def pencil(n,p):
    choices = [comps(k) for k in p]
    # v -> v + a*u + c rotates any two nonempty rows independently.
    for j in [j for j,k in enumerate(p) if k][-2:]:
        choices[j] = [x for x in choices[j] if x == min(x,x[1:]+x[:1],x[2:]+x[:2])]
    R = np.array(list(product(*choices)),np.int16)
    R = R[(R[:,:,1].sum(axis=1)-R[:,:,2].sum(axis=1))%3 == 0]
    lookup = np.full((n+1,n+1),-1,np.int16)
    for i,(a,b,c) in enumerate(profiles(n)): lookup[a,b] = i
    dirs = []
    for s in range(3):
        collapsed = sum(np.roll(R[:,j,:],s*j,axis=1) for j in range(3))
        v = np.sort(collapsed,axis=1)
        dirs.append(lookup[v[:,0],v[:,1]])
    dirs = np.stack(dirs,axis=1)
    assert np.min(dirs)>=0
    use = np.all(dirs!=0,axis=1)
    R,dirs = R[use],dirs[use]
    tabs = []
    for j,k in enumerate(p):
        t = np.zeros((k+1,k+1,k+1,2),np.int64)
        for x in comps(k): t[x[0],x[1]] = chars(x)
        tabs.append(t[R[:,j,0],R[:,j,1]])
    def coef(t):
        u,w = 1,0
        for T,k in zip(tabs,t):
            s,z = T[:,k,0],T[:,k,1]
            u,w = u*s-w*z,u*z+w*s-w*z
        return 2*u-w
    base,tr = [],[]
    # First three rows are the exact ordered equal-pair counts in each
    # marked layer. Their sum is twice the number of doubled sites.
    for j,k in enumerate(p):
        a,b,c = R[:,j,:].astype(np.int64).T
        base.append(k*(k-1))
        tr.append(2*(a*a+b*b+c*c-a*b-b*c-c*a-k))
    for k in ((3,6,12) if n==27 else (3,15)):
        for t in comps(k):
            if any(z>a for z,a in zip(t,p)) or (t[1]-t[2])%3: continue
            if 2*k==n and t>tuple(a-z for a,z in zip(p,t)): continue
            base.append(comb(p[0],t[0])*comb(p[1],t[1])*comb(p[2],t[2]))
            tr.append(coef(t))
    return R,dirs,np.array(base,np.int64),np.stack(tr)

# An integer-verified Farkas separator is required. Positive slack from the
# floating solver only proposes its coefficients; it never certifies itself.
def excluded(D):
    if not D.shape[1]: return True
    D = D[np.any(D!=0,axis=1)]
    if not len(D): return False
    if np.any(D.max(axis=1)<0) or np.any(D.min(axis=1)>0): return True
    scale = np.maximum(1,np.abs(D).max(axis=1))
    G = D/scale[:,None]
    F = np.vstack((G,-G))
    k,m = F.shape
    r = linprog(np.r_[np.zeros(m),1.], A_ub=np.c_[-F,-np.ones(k)],
                b_ub=np.zeros(k), A_eq=[np.r_[np.ones(m),0]],b_eq=[1.],
                bounds=(0,None),method="highs")
    if not r.success or r.fun<1.e-9: return False
    y = -r.ineqlin.marginals
    weights = [round(10**36*float(a-b)/int(s))
               for a,b,s in zip(y[:len(D)],y[len(D):],scale)]
    exact = sum(z*D[i].astype(object) for i,z in enumerate(weights) if z)
    return np.max(exact)<0

# Exact hereditary upper bounds obtained in runs 11 and 14; the two arrays
# bound a single fiber of a rank-one and rank-two projection, respectively.
bounds = {
    (27,7):([23,24,24,24,24,24],[18,19,19,19,19,19]),
    (27,6):([18,19,19,19,19,19],[12,13,13,13,13,13]),
    (30,7):([30]*6,[23,23,24,24,25,25]),
    (30,6):([23,23,24,24,25,25],[18,18,19,19,20,20])
}
def analyze(n,d,b,typed):
    P = profiles(n)
    layer,cell = bounds[n,d]
    need = np.array([next((k for k in range(b+1) if s<=cell[k] and 2*k<=s),99)
                     for s in range(n+1)],np.int16)
    data = {}
    for j,p in enumerate(P[1:],1):
        choices = [k for k in comps(b) if all(2*h<=s<=layer[h] for s,h in zip(p,k))]
        if not choices: continue
        R,dirs,base,tr = pencil(n,p)
        # min/max possible numbers of doubled sites, separately in each row.
        mi = need[R].sum(axis=2)
        ma = (R//2).sum(axis=2)
        groups = []
        H = (3**(d-1)-1)//2
        raw = H*tr+base[:,None]
        for k in choices:
            mask = np.all((mi<=k)&(ma>=k),axis=1)
            if np.any(mask): groups.append((k,mask))
        if not groups: continue
        data[j] = (dirs,raw,groups)
    live = set(data)
    rounds = [len(P)-1-len(live)]
    removed_allocations = 0
    while live:
        flags = np.array([i in live for i in range(len(P))])
        gone = []
        for j in sorted(live):
            dirs,raw,groups = data[j]
            ok = np.all(flags[dirs],axis=1)
            # Cheap first: forget the allocation but retain the exact total.
            full = ok & np.logical_or.reduce([mask for k,mask in groups])
            D = np.vstack((raw[:3].sum(axis=0)-2*b*3**(d-1),raw[3:]))
            if excluded(D[:,full]):
                gone.append(j); continue
            if typed:
                remaining = []
                for k,mask in groups:
                    ok2 = ok&mask
                    eq = raw[:,ok2].copy()
                    eq[:3] -= 2*3**(d-1)*np.array(k)[:,None]
                    if excluded(eq): removed_allocations += 1
                    else: remaining.append((k,mask))
                if not remaining: gone.append(j)
                else: data[j] = (dirs,raw,remaining)
        if not gone: break
        live.difference_update(gone); rounds.append(len(gone))
    print("length",n,"affine rank",d,"doubles",b,"typed",typed,
          "profile exclusions per round",rounds,"remaining",len(live),
          "separately excluded allocations",removed_allocations,
          "seconds",round(monotonic()-start,1),flush=True)
    if 0<len(live)<=6: print("remaining profiles",[P[i] for i in sorted(live)],flush=True)
    return bool(live)

# Give priority to all actual 27-term residual types, including exclusions
# where the marked triple was drawn from a site of multiplicity 4 or 5.
for n,d in ((27,7),(30,6),(30,7)):
    for b in range(6):
        alive = analyze(n,d,b,False)
        if alive and n==27 and monotonic()-start<225:
            analyze(n,d,b,True)
        if monotonic()-start>250: raise SystemExit
```
