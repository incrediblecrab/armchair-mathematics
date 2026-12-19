```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
import base64, hashlib, importlib.util, json, time, zlib
from itertools import combinations, permutations, product
from math import gcd, lcm
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.linalg import qr

start = time.monotonic()
print("SDP packages:", [s for s in ("cvxpy","clarabel","cvxopt","scs") if importlib.util.find_spec(s)], flush=True)
den = 5898240
pairs = list(combinations(range(6), 2))
I,J = np.array(pairs).T
bits = 1 << np.arange(15)
per = np.array(list(permutations(range(6))))
masks = np.arange(32768)
ok = np.ones(32768, dtype=bool)
for v in combinations(range(6),4):
    k = sum(1 << pairs.index(e) for e in combinations(v,2))
    ok &= (masks & k) != k
owner = np.full(32768,-1)
A, reps = [], []
for h in masks[ok]:
    if owner[h] != -1: continue
    a = np.zeros((6,6),dtype=np.int8)
    a[I,J] = a[J,I] = (h & bits) != 0
    rel = a[per[:,:,None],per[:,None,:]]
    orb = rel[:,I,J] @ bits
    assert np.all(ok[orb]) and np.all(owner[orb] == -1)
    owner[orb] = len(reps)
    reps.append(int(h))
    A.append(rel)
A = np.stack(A)
N = len(A)
assert N == 120 and (owner >= 0).sum() == ok.sum() == 27626
u,z = np.array([0,1,-1,0]),np.array([5,4,4,-8])
M = 48*np.outer(u,u)+np.outer(z,z)
def kernel(i,j):
    return M[2*A[:,:,i,0]+A[:,:,j,0],2*A[:,:,i,1]+A[:,:,j,1]]
xy = 96*A[:,:,0,1].astype(np.int64)
raw = A[:,:,2,3]*A[:,:,4,5]*(4096-(xy+kernel(2,3))*(xy+kernel(4,5)))
bad = np.logical_or.reduce([A[:,0,i,j]+A[:,0,i,k]+A[:,0,j,k]==1 for i,j,k in combinations(range(6),3)])
target = 640*raw.sum(1)-720*17*bad
assert bad.sum()==113

def root(a,r):
    return sum((1<<k)*a[...,i,j].astype(np.int64) for k,(i,j) in enumerate(combinations(range(r),2))) if r else np.zeros(a.shape[:-2],dtype=int)
def flag(a,r,slots):
    if r==0:
        i,j,k=slots
        return a[...,i,j]+a[...,i,k]+a[...,j,k]
    p=[sum((1<<j)*a[...,j,i].astype(np.int64) for j in range(r)) for i in slots]
    if r==4: return p[0]
    return 2*(4*np.minimum(*p)+np.maximum(*p))+a[...,slots[0],slots[1]]
Fs,Ds,meta,dnames=[],[],[],[]
rows=np.broadcast_to(np.arange(N)[:,None],(N,720))
for r in (0,2,4):
    s=(6-r)//2
    roots=root(A,r)
    f,g=flag(A,r,range(r,r+s)),flag(A,r,range(r+s,6))
    for hh in np.unique(roots):
        h=int(hh)
        a=np.zeros((r,r),dtype=int)
        for k,(i,j) in enumerate(combinations(range(r),2)):
            a[i,j]=a[j,i]=(h>>k)&1
        if any(root(a[np.ix_(v,v)],r)<h for v in permutations(range(r))): continue
        take=roots==h
        ids=np.unique(f[take])
        L=len(ids)
        fi,gi=np.searchsorted(ids,f[take]),np.searchsorted(ids,g[take])
        C=np.bincount((rows[take]*L+fi)*L+gi,minlength=N*L*L).reshape(N,L,L)
        assert np.array_equal(C,C.transpose(0,2,1))
        p=np.zeros(L,dtype=int)
        for v in product(range(3),repeat=r):
            w=np.array(v,dtype=int)
            if int(root(w[:,None]!=w[None,:],r)) != h: continue
            for ext in product(range(3),repeat=s):
                w=np.array(v+ext)
                idx=flag((w[:,None]!=w[None,:]).astype(int),r,range(r,r+s))
                p[np.searchsorted(ids,idx)] += 1
            break
        E=np.eye(L,dtype=np.int64)
        if p.any():
            k=int(p.argmax())
            Q=np.array([(p[k]*E[j]-p[j]*E[k])//gcd(int(p[k]),int(p[j])) for j in range(L) if j!=k],dtype=np.int64).reshape(-1,L)
        else: Q=E
        assert np.all(Q@p==0)
        if len(Q):
            Fs.append(Q@C@Q.T)
            meta.append((r,h,ids.tolist(),Q))
        if r==4:
            e=A[:,:,4,5].astype(np.int64)
            if not p.any():
                Ds.append(((9*e-4)*take).sum(1)); dnames.append(("lo",h))
            Ds.append(((2-3*e)*take).sum(1)); dnames.append(("hi",h))

keys, cols, ints, scales, seen=[],[],[],[],set()
def add(key,c):
    sc=int(np.abs(c).max())
    if not sc or key in seen: return
    seen.add(key); keys.append(key); cols.append(c/sc); ints.append(c); scales.append(sc)
def addvec(i,v):
    v=np.asarray(v,dtype=np.int64)
    nz=np.flatnonzero(v)
    if not len(nz): return
    v=v//gcd(*(int(abs(x)) for x in v[nz]))
    if v[nz[0]]<0: v=-v
    key=(i,tuple(map(int,v)))
    if key not in seen: add(key,np.einsum("i,kij,j->k",v,Fs[i],v))
for j,c in enumerate(Ds): add((-1,j),c)
for i,F in enumerate(Fs):
    e=np.eye(F.shape[1],dtype=np.int64)
    for j in range(len(e)):
        addvec(i,e[j])
        for k in range(j):
            addvec(i,e[j]+e[k]); addvec(i,e[j]-e[k])

def exactify(res):
    active=np.flatnonzero(res.x[:-1]>0)
    B=np.column_stack([ints[j] for j in active])
    w=res.x[active]*(720*den)/np.array([scales[j] for j in active])
    H=sp.Matrix(B[~bad].tolist())
    rows=list(H.T.rref()[1])
    H=H[rows,:]
    if rows:
        pivot=qr(np.asarray(H.tolist(),dtype=float)*w,pivoting=True,mode="economic")[2][:len(rows)].tolist()
        Hinv=H[:,pivot].inv()
    for precision in (10**8,10**16,10**30):
        x=[sp.Rational(round(float(v)*precision),precision) for v in w]
        if rows:
            err=sp.Matrix(target[~bad][rows].tolist())-H*sp.Matrix(x)
            for k,change in zip(pivot,Hinv*err): x[k]+=change
        if min(x)<0: continue
        d=lcm(*(int(v.q) for v in x))
        nums=[int(v*d) for v in x]
        R=target.astype(object)*d-B.astype(object)@np.array(nums,dtype=object)
        if any(R[~bad]) or min(R)<=-1: continue
        assert np.all(R[owner[ok]]>=0)
        print("Exact mask residual counts (zero,positive):",sum(R[owner[ok]]==0),sum(R[owner[ok]]>0))
        print("Exact normalized least positive residual:",Fraction(min(v for v in R if v>0),d*720*den))
        # Encode flags in their original (unprojected) basis; no floating point
        # or reconstruction of T3-nullspace bases is needed for replay.
        records=[]
        for j,n in zip(active,nums):
            if not n: continue
            i,v=keys[j]
            if i<0: records.append([*dnames[v],n])
            else:
                r,h,ids,Q=meta[i]
                vec=np.asarray(v)@Q
                records.append(["sq",r,h,[[t,int(c)] for t,c in zip(ids,vec) if c],n])
        packet=json.dumps({"den":d,"terms":records},separators=(",",":")).encode()
        print("Replacement SHA256 (uncompressed JSON):",hashlib.sha256(packet).hexdigest())
        print("Replacement data (zlib then base64):",base64.b64encode(zlib.compress(packet,9)).decode(),flush=True)
        return True
    print("Rational repair failed",flush=True)
    return False

b=target/(720*den)
for it in range(120):
    X=np.column_stack(cols+[bad.astype(float)])
    res=linprog(np.r_[np.zeros(len(cols)),-1.],A_ub=X,b_ub=b,
                bounds=[(0,None)]*len(cols)+[(None,None)],method="highs-ds",
                options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9,"time_limit":35.})
    if not res.success:
        print("LP stopped:",res.message,flush=True); break
    margin=float(res.x[-1])
    print("iteration, columns, margin, elapsed:",it,len(cols),margin,round(time.monotonic()-start,1),flush=True)
    if margin>1e-9 and exactify(res): break
    if time.monotonic()-start>235: break
    y=-res.ineqlin.marginals
    old=len(cols)
    for i,F in enumerate(Fs):
        eig,V=np.linalg.eigh(np.tensordot(y,F,axes=(0,0)))
        for k in np.flatnonzero(eig < -1e-8):
            v=V[:,k]/np.abs(V[:,k]).max()
            for s in (2,8,64): addvec(i,np.rint(s*v))
    if len(cols)==old:
        print("No additional columns",flush=True); break
```
