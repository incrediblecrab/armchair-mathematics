```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

from itertools import product, permutations
from functools import lru_cache
from math import comb, factorial
from time import monotonic
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

def comps(n):
    return [(n-i-j, i, j) for i in range(n+1) for j in range(n-i+1)]

def multi(t):
    return factorial(sum(t)) // np.prod([factorial(i) for i in t], dtype=np.int64)

@lru_cache(None)
def charpoly(w):
    A, B = [1], [0]
    for s, n in enumerate(w):
        for _ in range(n):
            rot = [((a,b), (-b,a-b), (b-a,-a))[s] for a,b in zip(A,B)]
            A = [a+b for a,b in zip(A+[0], [0]+[r[0] for r in rot])]
            B = [a+b for a,b in zip(B+[0], [0]+[r[1] for r in rot])]
    return np.array([A,B], dtype=np.int64)

# Center at sum(e_i). The doubles become delta_i=e_i-1, and W has
# total zero. H={v:sum(v_i)=0} is the direction space of their flat.
# Retain the full S7 orbit of every layer-balanced subset sum in H,
# not just the sum of its contributions across the 105 matchings.
types = [t for t in comps(7) if (t[1]-t[2]) % 3 == 0]
assert sum(multi(t) for t in types) == 729
ds = sorted({tuple(sorted(t,reverse=True)) for t in comps(7)} - {(7,0,0)})
pencils = {}
orbits = {}
for d in ds:
    assign = np.array([h for h in product(range(3),repeat=7)
                       if tuple(h.count(i) for i in range(3)) == d], dtype=np.int64)
    tied = len(set(d)) != 3
    mass = len(assign) // (2 if tied else 1)
    pencils[d] = mass
    for t in types:
        v = np.repeat(np.arange(3), t)
        n = np.bincount((assign @ v) % 3, minlength=3)
        trace = int(2*n[0]-n[1]-n[2])
        if tied:
            assert n[1] == n[2] and trace % 2 == 0
            orbits[d,t] = (trace//2,)
        else:
            orbits[d,t] = (trace, int(n[1]-n[2]))
assert sum(pencils.values()) == 364

excluded = {(1,15,0),(10,6,0),(12,2,2),(11,4,1)}
profiles = [(c,a,b) for c in range(16) for a in range(17-c)
            for b in [16-c-a] if a >= b and (a-b)%3 == 0 and (c,a,b) not in excluded]
profiles.sort(key=lambda p: -max(p))
start = monotonic()

def run(p):
    c,a,b = p
    # l=1: sum of eight W-points must avoid all vectors with t1=t2.
    # l=2: sum of seven W-points must avoid t0=t2+1: leave a zero
    # position u unmatched and pair opposite entries of v+delta_u.
    # l=0 is complementary to l=2.
    tests = {}
    for k in product(*(range(v+1) for v in p)):
        if (k[1]-k[2])%3: continue
        j = sum(k)
        if j == 8:
            if k > tuple(v-x for v,x in zip(p,k)): continue
            allowed = [t for t in types if t[1]!=t[2]]
        elif j == 7:
            allowed = [t for t in types if t[0]!=t[2]+1]
        elif j == 3:
            allowed = [t for t in types if t != (7,0,0)]  # cap
        elif k == (1,0,0):
            allowed = [t for t in types if t not in ((1,0,6),(0,2,5))]
        elif k == (2,0,0):
            allowed = [t for t in types if t != (1,6,0)]
        else:
            continue
        tests[k] = allowed

    rhs = [121*comb(v,2) for v in p] + [40*comb(v,3) for v in p] + [
        121*7*c, 40*comb(7,2)*c, 40*7*comb(c,2), 121*c*a*b, 121*7*a*b]
    rid = {}
    for d in ds:
        for k in tests:
            rid[d,k] = list(range(len(rhs), len(rhs)+len(orbits[d,types[0]])))
            rhs.extend([0]*len(rid[d,k]))

    tabs = [np.array(comps(v),dtype=np.int64) for v in p]
    ids = np.array(list(product(*(range(len(t)) for t in tabs))),dtype=np.int64)
    W0 = np.stack([t[ids[:,i]] for i,t in enumerate(tabs)],axis=1)
    enc = 17**np.arange(5,-1,-1,dtype=np.int64)
    def code(j):
        return np.concatenate([np.roll(W0[:,i,:],j*i,axis=1) for i in (1,2)],axis=1) @ enc
    can = (code(0)<=code(1)) & (code(0)<=code(2))
    residue = (W0[:,:,1]-W0[:,:,2]).sum(axis=1)%3
    K = [np.stack([charpoly(tuple(map(int,w))) for w in t]) for t in tabs]
    groups = []
    for d in ds:
        dt = np.array(d)
        J = (d[1]+2*d[2])%3
        sel = can & (residue==J)
        W, I = W0[sel], ids[sel]
        v2 = W*(W-1)//2
        v3 = v2*(W-2)//3
        rows = list(range(11))
        V = list(v2.sum(axis=2).T) + list(v3.sum(axis=2).T)
        V += [W[:,0]@dt,W[:,0]@(dt*(dt-1)//2),v2[:,0]@dt]
        V += [sum(z[...,i]*W[:,1,j]*W[:,2,(-i-j)%3] for i,j in product(range(3),repeat=2))
              for z in (W[:,0],dt)]
        for k in tests:
            x,y = K[0][I[:,0],:,k[0]].T
            for i in (1,2):
                g,h = K[i][I[:,i],:,k[i]].T
                x,y = x*g-y*h, x*h+y*g-y*h
            x,y = ((x,y),(-y,x-y),(y-x,-x))[(-sum(k)*J)%3]
            rows.extend(rid[d,k])
            V.append(2*x-y)
            if len(rid[d,k])==2: V.append(y)
        groups.append((pencils[d],np.array(rows),np.unique(np.stack(V,axis=1),axis=0).T.copy()))
    for k,allowed in tests.items():
        rows = [r for d in ds for r in rid[d,k]]
        V = np.array([[-v for d in ds for v in orbits[d,t]] for t in allowed],dtype=np.int64).T
        groups.append((int(np.prod([comb(n,i) for n,i in zip(p,k)])),np.array(rows),V))

    # Each virtual simplex counts subset sums in allowed coordinate orbits.
    # Compare its orbital character sums to the pencil histograms, one
    # equality per pencil type and independent real character component.
    rhs = np.array(rhs,dtype=np.int64)
    rr,cc,vv = [],[],[]
    lens = []
    off = 0
    scales = np.ones(len(rhs),dtype=np.int64)
    for n,rows,V in groups:
        assert V.shape[1] and V.shape[0]==len(rows)
        i,j = np.nonzero(V)
        rr.append(rows[i]); cc.append(j+off); vv.append(V[i,j])
        scales[rows] = np.maximum(scales[rows],np.max(np.abs(V),axis=1))
        lens.append(V.shape[1]); off += V.shape[1]
    scales = np.maximum(scales,np.abs(rhs))
    M = sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),
                          shape=(len(rhs),off)).tocsr()
    G = sparse.diags(1/scales) @ M
    U = sparse.hstack((sparse.vstack((G,-G)), -np.ones((2*len(rhs),1))),format="csr")
    E = sparse.coo_matrix((np.ones(off),(np.repeat(np.arange(len(groups)),lens),np.arange(off))),
                          shape=(len(groups),off+1)).tocsr()
    remaining = 272-(monotonic()-start)
    if remaining < 1: return "time limit"
    sol = linprog(np.r_[np.zeros(off),1.],A_ub=U,b_ub=np.r_[rhs/scales,-rhs/scales],
                  A_eq=E,b_eq=[g[0] for g in groups],bounds=(0,None),method="highs-ds",
                  options={"time_limit":min(9.,remaining)})
    label = "no exclusion"
    if sol.success and sol.fun>1e-9:
        z = -sol.ineqlin.marginals
        v = z[:len(rhs)]-z[len(rhs):]
        iv = np.array([int(round(float(x)*10**19/int(s))) for x,s in zip(v,scales)],dtype=object)
        lb = -sum(int(x)*int(y) for x,y in zip(iv,rhs))
        for n,rows,V in groups:
            nz = np.flatnonzero(iv[rows])
            if len(nz): lb += n*int((iv[rows[nz]]@V[nz].astype(object)).min())
        if lb>0: label = f"EXCLUDED exact margin {lb}, {np.count_nonzero(iv)} multipliers"
    elif not sol.success:
        label = "solver status "+str(sol.status)
    return (len(tests),len(rhs),off,label)

for p in profiles:
    print(p,run(p),flush=True)
    if monotonic()-start > 271: break
```
