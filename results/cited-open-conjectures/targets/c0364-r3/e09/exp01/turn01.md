```python
import os, tempfile, time
from itertools import permutations
import numpy as np
from sympy import prevprime

start = time.monotonic()
work = tempfile.mkdtemp(prefix="hive7thirds-")
print("Work directory:", work, flush=True)

P = [(i,j) for i in range(8) for j in range(8-i)]
I = [p for p in P if min(*p,7-sum(p)) > 0]
ii = [P.index(p) for p in I]
steps = {(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)}
neighbors = [{P.index((i+a,j+b)) for a,b in steps if (i+a,j+b) in P} for i,j in P]
rows = []
for k in range(len(P)):
    for l in sorted(neighbors[k]):
        if k >= l:
            continue
        uv = neighbors[k] & neighbors[l]
        if len(uv) == 2:
            row = np.zeros(len(P), np.int8)
            row[[k,l]] = 1
            row[list(uv)] = -1
            rows.append(row)
R = np.array(rows)
A = R[:,ii].copy()
assert R.shape == (63,36) and A.shape == (63,15)
weights = 3**np.arange(15,dtype=np.int32)
def digits(x,n):
    return ((x[:,None] // weights[:n]) % 3).astype(np.int8)
lo = digits(np.arange(3**8),8)
hi = digits(np.arange(3**7),7)
perms = []
for perm in permutations(range(3)):
    def tr(p):
        t = (*p,7-sum(p))
        return t[perm[0]],t[perm[1]]
    perms.append([I.index(tr(p)) for p in I])
# Sign reversal is used only for the rank screen, not to discard feasible lifts.
def symcodes(d,sl):
    return np.array([v @ weights[np.asarray(perm)[sl]]
                     for perm in perms for v in (d,(-d)%3)])
L = symcodes(lo,slice(0,8))
U = symcodes(hi,slice(8,15))
bits = np.left_shift(np.uint64(1),np.arange(63,dtype=np.uint64))
ALL = np.uint64(2**63-1)
def masks(v):
    return (v.astype(np.uint64) @ bits)
def masks12(d,a):
    s = (d @ a.T)%3
    return masks(s==1),masks(s==2)
l1,l2 = masks12(lo,A[:,:8])
u1,u2 = masks12(hi,A[:,8:])
lz = ALL ^ (l1|l2)
ids,zz = [],[]
lowids = np.arange(len(lo),dtype=np.int32)
for h in range(len(hi)):
    x = h*len(lo)+lowids
    keep = (x>0) & np.all(x <= L+U[:,h,None],axis=0)
    if np.any(keep):
        z = (lz & (ALL ^ (u1[h]|u2[h]))) | (l1 & u2[h]) | (l2 & u1[h])
        ids.append(x[keep])
        zz.append(z[keep])
ids = np.concatenate(ids)
zz = np.concatenate(zz)
print("Nonzero ternary patterns:",3**15-1,"rank-symmetry representatives:",len(ids),flush=True)

# Fast exact exclusions: an explicit nonzero 0/1 vector in the tight-row kernel.
b = ((np.arange(1,2**15)[:,None] >> np.arange(15)) & 1).astype(np.int8)
w = np.unique(masks(b @ A.T != 0))
best = sorted(w,key=lambda k:int(k).bit_count())[:768]
for k in best:
    keep = (zz & k)!=0
    if not np.all(keep):
        zz,ids = zz[keep],ids[keep]
print("After 0/1 kernel witnesses:",len(ids),flush=True)

# Test the space of displacements constant on each of the two nonzero colors.
keep = np.zeros(len(ids),bool)
for s in range(0,len(ids),4096):
    sl = slice(s,s+4096)
    d = digits(ids[sl],15)
    z = ((zz[sl,None] & bits)!=0)
    a = ((d==1).astype(np.int8) @ A.T)*z
    b = ((d==2).astype(np.int8) @ A.T)*z
    aa = (a*a).sum(1)
    bb = (b*b).sum(1)
    ab = (a*b).sum(1)
    keep[sl] = np.where((d==1).any(1) & (d==2).any(1),aa*bb>ab*ab,aa+bb>0)
ids,zz = ids[keep],zz[keep]
np.savez(os.path.join(work,"screen.npz"),ids=ids,zz=zz,R=R,ii=ii,P=P,perms=perms)
print("After color-space kernel witnesses:",len(ids),flush=True)

# rank_Q(A_Z)=15 iff det(A_Z^T A_Z)>0. Compute singularity modulo coprime
# primes until their product exceeds the exact Hadamard diagonal-product bound.
outer = (A[:,:,None]*A[:,None,:]).reshape(63,225)
subset = ((np.arange(512)[:,None] >> np.arange(9)) & 1).astype(np.int8)
tabs = [subset @ outer[i:i+9] for i in range(0,63,9)]
primes = [65537]
for _ in range(3):
    primes.append(int(prevprime(primes[-1])))
invs = []
for p in primes:
    t = [0,1]+[0]*(p-2)
    for k in range(2,p):
        t[k] = p-(p//k)*t[p%k]%p
    invs.append(np.array(t,dtype=np.int64))
def nonsingular(G,p,inv):
    X = G.astype(np.int64)%p
    idx = np.arange(len(X))
    ans = np.zeros(len(X),bool)
    for k in range(15):
        col = X[:,k:,k]!=0
        good = col.any(1)
        if not good.all():
            X,idx,col = X[good],idx[good],col[good]
            if not len(X):
                return ans
        piv = k+col.argmax(1)
        g = np.flatnonzero(piv!=k)
        if len(g):
            X[g,k],X[g,piv[g]] = X[g,piv[g]].copy(),X[g,k].copy()
        if k<14:
            f = (X[:,k+1:,k]*inv[X[:,k,k],None])%p
            X[:,k+1:,k+1:] = (X[:,k+1:,k+1:]-f[:,:,None]*X[:,None,k,k+1:])%p
    ans[idx] = True
    return ans
def exactfull(z):
    G = sum((T[((z >> np.uint64(9*j)) & np.uint64(511)).astype(np.intp)].astype(np.int16)
             for j,T in enumerate(tabs))).reshape(-1,15,15)
    diag = np.diagonal(G,axis1=1,axis2=2)
    assert diag.max() <= 12
    bound = diag.prod(axis=1,dtype=np.int64)
    todo = np.flatnonzero(bound>0)
    ans = np.zeros(len(z),bool)
    product = 1
    for p,inv in zip(primes,invs):
        if not len(todo):
            break
        ok = nonsingular(G[todo],p,inv)
        ans[todo[ok]] = True
        product *= p
        todo = todo[~ok]
        if product > 12**15:
            todo = todo[:0]
        else:
            todo = todo[bound[todo]>=product]
    assert not len(todo)
    return ans
surv = []
done = 0
for s in range(0,len(ids),1024):
    end = min(len(ids),s+1024)
    surv.extend(ids[s:end][exactfull(zz[s:end])].tolist())
    done = end
    if time.monotonic()-start > 235:
        break
np.savez(os.path.join(work,"rank.npz"),surv=np.array(surv,np.int32),done=done)
print("Exact Gram rank tests completed:",done,"of",len(ids),
      "full-rank representatives:",len(surv),"first 30:",surv[:30],
      "seconds:",round(time.monotonic()-start,1),flush=True)
```
