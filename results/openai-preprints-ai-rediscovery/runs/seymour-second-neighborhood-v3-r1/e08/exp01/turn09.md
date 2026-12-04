```python
from itertools import product, islice
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

# Exhaust a FOUR-pair cycle covering the vertex set. The only internal arcs
# are the two directed 4-cycles. Enumerate every admissible cross relation,
# modulo simultaneous rotation. Keep at most one omitted genuine second.
m, n = 4, 8
u, v = np.arange(4), np.arange(4,8)
s, p = (u+1)%4, (u-1)%4
I = np.eye(n,dtype=np.int64)
stats = Counter()
first = {}
spec = list(product(range(2), range(3), range(3)))

def signed(F):
    return F - ((F@F > 0) & (F == 0) & (I == 0)).astype(np.int64)

def adj_test(A):
    C = np.broadcast_to(I,A.shape).copy()
    for k in range(1,n):
        C = A@C
        tr = C.trace(axis1=1,axis2=2)
        assert np.all(tr%k == 0)
        C -= (tr//k)[:,None,None]*I
    tr = (A@C).trace(axis1=1,axis2=2)
    assert np.all(tr%n == 0)
    d = tr//n
    ok = (d!=0) & (np.min(C*np.sign(d)[:,None,None],axis=(1,2))>=0)
    return np.flatnonzero(ok), C, d

def exact_alternative(N):
    k = len(N)
    res = linprog(np.zeros(k),A_ub=N.T,b_ub=np.zeros(k),A_eq=np.ones((1,k)),
                  b_eq=[1],bounds=(0,None),method="highs")
    dual = res.success
    if not dual:
        assert res.status==2
        res = linprog(np.ones(k),A_ub=-N,b_ub=-np.ones(k),bounds=(1,None),method="highs")
        assert res.success
    f = [Fraction(float(t)).limit_denominator(100000) for t in res.x]
    den = lcm(*(x.denominator for x in f))
    z = np.array([int(x*den) for x in f],dtype=object)
    if dual: assert min(z)>=0 and max(z)>0 and max(z@N)<=0
    else: assert min(z)>0 and min(N@z)>0
    return dual,z

def check(block):
    codes = np.array(block)
    F = np.zeros((len(block),n,n),dtype=np.int64)
    F[:,u,u[s]] = F[:,v,v[s]] = 1
    # Matched pairs missing. u_i -> v_{i+1} impossible by the K hypothesis.
    for i in range(4):
        t = np.array(spec)[codes[:,i]]
        F[:,v[s[i]],u[i]] = t[:,0]
        for j,k in ((i-1,1),(i-2,2)):
            F[:,u[i],v[j]] = t[:,k]==1
            F[:,v[j],u[i]] = t[:,k]==2
    R = (F+F@F)>0
    good = np.ones(len(F),dtype=bool)
    for i in range(4):
        K = (F[:,v[i],:]>0)&~R[:,u[i],:]
        L = (F[:,:,u[i]]>0)&~R[:,:,v[i]]
        good &= K[:,v[s[i]]]&L[:,u[p[i]]]&(K.sum(1)==1)&(L.sum(1)==1)
    F,R,codes = F[good],R[good],codes[good]
    stats["valid rotation orbits"] += len(F)
    if not len(F): return
    M = signed(F)
    owner,a,b = np.where(M==-1)
    keep = ~np.any((a[:,None]==u)&(b[:,None]==v),axis=1)
    owner,a,b = owner[keep],a[keep],b[keep]
    stats["one-omission tests on orbit representatives"] += len(a)
    A = M[owner].copy()
    A[np.arange(len(A)),a,b] = 0
    hits,C,d = adj_test(A)
    stats["nonnegative inverses"] += len(hits)
    for z in hits:
        i = owner[z]
        B = C[z]*int(np.sign(d[z]))
        assert np.array_equal(A[z]@B,abs(d[z])*I)
        w = B.sum(1)
        assert min(w)>0
        ys = {}
        for mask in (15,1,2,4,8,3,6,12,9,7,14,13,11,5,10):
            h = np.array([mask>>j & 1 for j in range(4)])
            J = F[i].copy()
            J[u,v] += h
            D = np.zeros_like(I)
            D[u,v] = h*(1+R[i,u,v].astype(np.int64))
            D[u,v[s]] = -np.maximum(h,h[s])
            assert np.array_equal(signed(J),M[i]+D)
            N = A[z]+D
            if min(N@w)>0: break
            blocked,y = exact_alternative(N)
            if not blocked: break
            assert max((y@N)@B)<=0
            ys[mask] = y.tolist()
        if len(ys)<15:
            stats["first successful refit: mask "+str(mask)] += 1
        else:
            stats["all batches blocked"] += 1
            if not first:
                first.update(code=codes[i].tolist(),arcs=np.argwhere(F[i]).tolist(),
                             omitted=[int(a[z]),int(b[z])],det_abs=int(abs(d[z])),
                             weights=w.tolist(),duals=ys)

orbits = (t for t in product(range(len(spec)),repeat=4)
          if all(t<=t[k:]+t[:k] for k in (1,2,3)))
while block := list(islice(orbits,256)):
    stats["cross-relation rotation orbits"] += len(block)
    check(block)
print(dict(stats))
print("first all-batch one-omission relaxation, if any:",first)
```
