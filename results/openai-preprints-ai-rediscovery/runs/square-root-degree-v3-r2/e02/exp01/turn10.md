```python
import itertools as it
import math
import time
from collections import Counter
from fractions import Fraction

import numpy as np
from scipy.optimize import minimize

def search(k):
    start = time.monotonic()
    N = 1 << k
    den = N*N
    full = (1 << N)-1
    bits = np.arange(N)
    W = ((np.arange(full+1)[:,None] >> bits) & 1).astype(np.int16)
    for j in range(k):
        d = 1 << j
        v = W.reshape(-1,2*d)
        l,r = v[:,:d].copy(),v[:,d:].copy()
        v[:,:d],v[:,d:] = l+r,l-r
    maps = []
    for p in it.permutations(range(k)):
        q = np.array([sum(((x>>j)&1)<<p[j] for j in range(k)) for x in range(N)])
        maps.extend(q^a for a in range(N))
    maps = np.array(maps)
    inc = ((bits[:,None]>>np.arange(k))&1)
    sing = 1<<np.arange(k)
    seen = set()
    counts = Counter()
    pending = {}
    Q = 1 << 23
    reciprocal = np.array([0]+[(Q+i-1)//i for i in range(1,2*N*N+1)])
    for a in range(1,full):
        if a in seen or int(W[a,0])*2>N:
            continue
        seen.update((((a>>maps)&1) @ (1<<bits)).tolist())
        bb = []
        b = full^a
        while b:
            if W[b,0]>=W[a,0]:
                bb.append(b)
            b = (b-1)&(full^a)
        if not bb:
            continue
        wa = W[a].astype(np.int64)
        ss,tt = np.array(list(it.product(np.flatnonzero(wa[1:])+1,range(1,N)))).T
        loads = np.vstack((np.zeros(k,dtype=int),inc[1:],inc[ss]+inc[tt]))
        M = np.column_stack((1-loads.sum(axis=1)%2,loads))
        deg = M.sum(axis=1)
        cutoffs = sorted(set(deg),reverse=True)
        for sl in range(0,len(bb),1500):
            ids = np.array(bb[sl:sl+1500])
            wb = W[ids].astype(np.int64)
            one = wb*wa[0]+wb[:,0,None]*wa
            B = np.abs(np.column_stack((den-6*wa[0]*wb[:,0],6*one[:,sing])))
            counts["predicate pairs"] += len(ids)
            ix = np.flatnonzero(B.sum(axis=1)>den)
            if not len(ix):
                continue
            counts["nontrivial L1"] += len(ix)
            ids,wb,one,B = ids[ix],wb[ix],one[ix],B[ix]
            active = np.column_stack((B[:,0]!=0,one[:,1:]!=0,wb[:,tt]!=0))
            live = np.arange(len(B))
            for cutoff in cutoffs:
                if not len(live):
                    break
                sel = deg>=cutoff
                supp = active[live][:,sel].astype(np.int64)
                c = supp @ M[sel]
                T = supp.sum(axis=1)
                vals = B[live]
                ok = (T>0) & np.all((c>0)|(vals==0),axis=1) & (
                    T*(vals*vals*reciprocal[c]).sum(axis=1)<=den*den*Q)
                counts["batch certified"] += int(ok.sum())
                live = live[~ok]
            for i in live:
                order = np.argsort(-B[i],kind="stable")
                order = order[B[i,order]>0]
                m = np.unique(M[active[i]][:,order],axis=0)
                rows = tuple(tuple(map(int,row)) for row in m if not np.any(
                    np.all(m>=row,axis=1)&np.any(m>row,axis=1)))
                sig = (tuple(map(int,B[i,order])),rows)
                pending.setdefault(sig,(a,int(ids[i]),order.tolist()))
    failures = []
    for (b,rows),pair in pending.items():
        M = np.array(rows)
        B = np.array(b)/den
        T = len(M)
        c = M.sum(axis=0)
        for t in range(2000):
            if T*np.sum(B**2/c)<1+1e-12:
                exact = sum(Fraction(T*v*v,den*den*int(j)) for v,j in zip(b,c))
                if exact<=1:
                    break
            c += M[np.argmax(M @ ((B/c)**2))]
            T += 1
        else:
            sol = minimize(lambda x:-B@x, np.full(len(B),1/math.sqrt(max(M.sum(axis=1)))),
                           jac=lambda x:-B,bounds=[(0,1)]*len(B),
                           constraints=[dict(type='ineq',fun=lambda x:1-M@(x*x),
                                             jac=lambda x:-2*M*x)],
                           method='SLSQP',options={'ftol':1e-12,'maxiter':150})
            u = np.rint(sol.x*10**6).astype(np.int64)
            num = int(np.array(b)@u)
            load = int(max(M@(u*u)))
            if num*num>den*den*load:
                print("EXACT WIN:",k,pair,b,rows,u.tolist(),num,den,load,flush=True)
                return
            failures.append((num/(den*math.sqrt(load)),pair,b,rows))
    print("Block size",k,dict(counts),"greedy signatures",len(pending),
          "no exact upper bound",len(failures),"seconds",round(time.monotonic()-start,1),
          flush=True)
    if failures:
        print("Highest unresolved:",sorted(failures,reverse=True)[:3],flush=True)

for k in (2,3,4):
    search(k)
```
