```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools as it
import math
import time
from collections import Counter
from fractions import Fraction as F
import numpy as np

k, code = 10, 12608878368396
b = np.array([101,3,2,107,1,6,8,113,6,8], dtype=np.int64)
B = int(sum(b))
A = np.zeros((k,k), dtype=np.int64)
for j in range(k):
    for i in range(j):
        A[i,j] = A[j,i] = (code >> (j*(j-1)//2+i)) & 1
tri = [sum(1<<i for i in I) for I in it.combinations(range(k),3)
       if all(A[i,j] for i,j in it.combinations(I,2))]
assert tri and not any(all(A[i,j] for i,j in it.combinations(I,2))
                       for I in it.combinations(range(k),4))
masks = np.array([m for m in range(1<<k) if not any((m&t)==t for t in tri)])
bits = ((masks[:,None]>>np.arange(k))&1).astype(np.int64)
indep = np.array([not any(A[i,j] and m>>i&1 and m>>j&1
                          for j in range(k) for i in range(j)) for m in range(1<<k)])
left,right = np.triu_indices(len(masks))
ok = indep[masks[left]&masks[right]]
left,right = left[ok],right[ok]
print("core, masses, triangles, legal single masks, legal unordered adjacent pairs",
      code,b.tolist(),len(tri),len(masks),len(left),flush=True)

# First certify every nonadjacent pair, indeed any number of pairwise
# nonadjacent new cells, using the SAME old negative Gram for every mask.
def independent_certificate():
    L = 10000
    w = b/B
    sw = np.sqrt(w)
    d,P = np.linalg.eigh(-A*sw[:,None]*sw)
    pos = d>1e-12
    R = np.rint(L*P[:,pos]*np.sqrt(d[pos])/sw[:,None]).astype(np.int64)
    K = R@R.T
    bb = np.outer(b,b).astype(object)
    u = F(int(np.sum(bb*(A*L**2+K).astype(object)**2)),B**2*L**4)
    H = R/L
    S,U = np.linalg.eigh(H.T @ (w[:,None]*H))
    a = (bits*w)@H@U
    s = bits@w
    assert min(S)>0
    for t in [F(i,1000) for i in range(math.floor(1000*u)+1,445)]+[F(4,9)]:
        tf,delta = float(t),float(t-u)
        lo,hi = np.zeros(len(a)),np.full(len(a),8.)
        for _ in range(43):
            h = (lo+hi)/2
            y = -a/(S+h[:,None])
            D = np.sum(y*y,axis=1)**2
            grow = h*h*(tf-D)<delta*D
            lo,hi = np.where(grow,h,lo),np.where(grow,hi,h)
        Y = np.rint(L*((-a/(S+hi[:,None]))@U.T)).astype(np.int64)
        Y[s<=tf+math.sqrt(tf*delta)-1e-12] = 0
        count = 0
        for bit,row in zip(bits,Y):
            g = (R@row+L**2*bit).astype(object)
            V = F(int(b@(g*g)),B*L**4)
            D = F(sum(int(z)**2 for z in row)**2,L**4)
            if D<=t and (V<=t or (V-t)**2 <= (t-u)*(t-D)):
                count += 1
            else:
                break
        if count==len(masks):
            print("all mutually nonadjacent added cells: exact uniform actual upper",t,
                  "old upper",u,"single certificates",count,flush=True)
            return
    print("no common-Gram reduction certified",flush=True)

independent_certificate()

# For two ADJACENT new cells of arbitrary masses, cover the whole triangle
# (old mass, first new mass, second new mass), rather than fixing the first mass.
# Each patch uses a rational PSD certificate C. Its upper is homogeneous
# quadratic in these three masses. Testing all six mixed corner coefficients
# proves the bound on the closed patch, not only at sampled masses.
L,Q = 512,1<<18
assert L**4 == Q**2
stats = Counter()
top = (-1.,None)
largest_upper = F(0)
failed_examples = []
cutoff = time.monotonic()+210

def mixed_bound(C,V):
    return np.max((V @ C) @ V.T,axis=(1,2))

def record(nums,d):
    global largest_upper
    if len(nums):
        largest_upper = max(largest_upper,F(int(nums.max()),Q*d*d))

def children(V):
    a,b0,c = 2*V
    ab,bc,ac = V[0]+V[1],V[1]+V[2],V[0]+V[2]
    return [np.array(x) for x in [(a,ab,ac),(ab,b0,bc),(ac,bc,c),(ab,bc,ac)]]

def patch(ids,V,depth,miss):
    global top
    if not len(ids):
        return
    d = 1<<depth
    s,x,y = map(int,V.sum(axis=0))
    masses = np.array([*(b*s),B*x,B*y],dtype=np.int64)
    sw = np.sqrt(masses/(3*d*B))
    n = len(ids)
    G = np.zeros((n,k+2,k+2),dtype=np.int64)
    G[:,:k,:k] = A
    G[:,:k,k] = G[:,k,:k] = bits[left[ids]]
    G[:,:k,k+1] = G[:,k+1,:k] = bits[right[ids]]
    G[:,k,k+1] = G[:,k+1,k] = 1
    ev,P = np.linalg.eigh(G*sw[:,None]*sw)
    p = np.sum(np.maximum(ev,0)**2,axis=1)
    j = int(np.argmax(p))
    if p[j]>top[0]:
        g = math.gcd(*map(int,masses))
        top = (float(p[j]),(int(masks[left[ids[j]]]),int(masks[right[ids[j]]]),
                            (masses//g).tolist()))
    if p[j]>4/9-1e-11:
        R = np.rint(10**7*P[j]*np.sqrt(np.maximum(ev[j],0))/sw[:,None]).astype(np.int64)
        K = R.astype(object)@R.T.astype(object)
        low = F(int(np.sum(np.outer(masses,masses).astype(object)*K*(2*10**14*G[j]-K))),
                int(sum(masses))**2*10**28)
        if low>F(4,9):
            print("CROSSING",code,"masks",int(masks[left[ids[j]]]),int(masks[right[ids[j]]]),
                  "adjacent new cells, masses",masses.tolist(),"R/10^7",R.tolist(),"lower",low,
                  flush=True)
            raise SystemExit
    R = np.rint(L*P*np.sqrt(np.maximum(-ev,0))[:,None,:]/sw[:,None]).astype(np.int64)
    assert int(np.max(np.abs(R)))**2*(k+2)+L**2 < 2**31
    T = L**2*G + R@R.swapaxes(1,2)
    E = (T*T+Q-1)//Q
    assert int(E.max())*B**2 < 2**61
    C = np.empty((n,3,3),dtype=np.int64)
    C[:,0,0] = ((b@E[:,:k,:k])@b+B**2-1)//B**2
    C[:,0,1:] = C[:,1:,0] = ((b@E[:,:k,k:])+B-1)//B
    C[:,1:,1:] = E[:,k:,k:]
    assert int(C.max())*9*(2*d)**2 < 2**62
    z = mixed_bound(C,V)
    good = 9*z<=4*Q*d*d
    record(z[good],d)
    stats["sampled rational Gram patches"] += n
    stats["directly certified patches"] += int(good.sum())
    if np.all(good):
        return
    C,ids = C[~good],ids[~good]
    if depth==9:
        miss.update(ids.tolist())
        return
    for child in children(V):
        z = mixed_bound(C,child)
        easy = 9*z<=4*Q*(2*d)**2
        record(z[easy],2*d)
        stats["patches certified with parent Gram"] += int(easy.sum())
        patch(ids[~easy],child,depth+1,miss)

order = np.random.default_rng(31241).permutation(len(left))
for off in range(0,len(order),144):
    if time.monotonic()>cutoff:
        break
    ids = order[off:off+144]
    miss = set()
    patch(ids,np.eye(3,dtype=np.int64),0,miss)
    stats["fully certified adjacent pairs"] += len(ids)-len(miss)
    stats["unresolved adjacent pairs"] += len(miss)
    for j in sorted(miss)[:max(0,5-len(failed_examples))]:
        failed_examples.append((int(masks[left[j]]),int(masks[right[j]])))
print("ADJACENT SUMMARY",dict(stats),"of",len(left),"legal unordered pairs",
      "largest certified patch upper",largest_upper,"unresolved examples",failed_examples,
      "highest numerical sample (not a certificate)",top,flush=True)
```
