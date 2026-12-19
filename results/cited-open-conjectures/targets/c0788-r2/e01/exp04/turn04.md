```python
from itertools import combinations_with_replacement, product
from math import gcd
from time import monotonic
import numpy as np

start = monotonic()
rng = np.random.default_rng(41309)

def budget():
    if monotonic() - start > 240:
        raise TimeoutError

def chain(m):
    q, out = 1, []
    while q < m:
        r = next(i for i in range(2, m//q + 1) if (m//q) % i == 0)
        q *= r
        out.append(q)
    return out + [2*m]

def table(n, L, q, prev):
    # Counts k=(n/q)u. Their height equation only sees heights modulo q.
    # Previous-level profiles need not be tested a second time.
    s = n//q
    caps = np.array(L, dtype=np.int16)//s
    if sum(map(int,caps)) < q:
        return np.empty((0,len(L)),dtype=np.int16)
    tail = np.indices(tuple(int(c)+1 for c in caps[1:]), dtype=np.int16)
    tail = tail.reshape(len(L)-1,-1).T
    head = q - tail.sum(axis=1,dtype=np.int16)
    ok = (head >= 0) & (head <= caps[0])
    U = np.column_stack((head[ok],tail[ok]))
    U = U[np.any(U%(q//prev) != 0,axis=1)]
    K = s*U
    U = U[(K*(np.array(L,dtype=np.int16)-K)).sum(axis=1) >= n//2-1]
    rng.shuffle(U)
    return np.ascontiguousarray(U)

def sieve(H,U,q):
    j = 0
    while len(H) and j<len(U):
        budget()
        step = min(512,max(1,2*q),max(1,350000//len(H)))
        dots = H @ U[j:j+step].T
        H = H[~np.any(dots%q==0,axis=1)]
        j += step
    return H

def search(n,L):
    f = len(L)
    levels = chain(n//2)
    offsets, tables, last = {},{},{}
    P = [np.array((0,)+tail,dtype=np.int16) for tail in product(range(2),repeat=f-1)
         if all(L[i]!=L[i+1] or ((0,)+tail)[i]<=((0,)+tail)[i+1] for i in range(f-1))]
    lifted = fringe = 0
    for g in range(1,n+1):
        if n%g:
            continue
        # Translate h0 to zero, then a unit times h1 equals gcd(h1,n) modulo n.
        H = np.zeros((1,f),dtype=np.int16)
        prev = 1
        for q in levels:
            if not len(H):
                break
            budget()
            r = q//prev
            if r not in offsets:
                offsets[r] = np.indices((r,)*(f-2),dtype=np.int16).reshape(f-2,-1).T
            D = offsets[r]
            X = np.repeat(H,len(D),axis=0)
            X[:,1] = g%q
            X[:,2:].reshape(len(H),len(D),f-2)[:] += prev*D[None,:,:]
            if q not in tables:
                tables[q] = table(n,L,q,prev)
            U = tables[q]
            if q<n:
                # k is even in every coordinate, so this witness works for all parities.
                H = sieve(X,U,q)
            else:
                for p in P:
                    eligible = np.ones(len(X),dtype=bool)
                    for i,j in combinations_with_replacement(range(f),2):
                        if i!=j and p[i]==p[j]:
                            eligible &= X[:,i]!=X[:,j]
                    Y = X[eligible]
                    lifted += len(Y)
                    if not len(Y):
                        continue
                    key = tuple(p)
                    if key not in last:
                        last[key] = (U @ p)%2==0
                    Y = sieve(Y,U[last[key]],q)
                    fringe += len(Y)
                    if len(Y):
                        print("NO SATURATED WITNESS n,L,p,h:",n,L,p.tolist(),Y[0].tolist(),flush=True)
                        return lifted,fringe
            prev = q
    return lifted,fringe

def shapes(n,f):
    m = n//2
    if f==6:
        t = n//4
        return [tuple(sorted((2*t,2*t,t,t,t,t+1),reverse=True))]
    # Generate partitions of the deficit m-1, rather than scanning m^5 lengths.
    def rec(left,k,lo):
        if k==1:
            if left>=lo:
                yield (left,)
        else:
            for d in range(lo,left//k+1):
                for rest in rec(left-d,k-1,d):
                    yield (d,)+rest
    return [tuple(m-d for d in ds) for ds in rec(m-1,5,0)]

jobs = [(16,5),(16,6),(18,5),(20,6),(20,5),(24,6),(22,5),(28,6),
        (24,5),(32,6),(26,5),(36,6),(28,5),(40,6),(30,5),(48,6),
        (32,5),(44,6),(36,5),(52,6),(40,5),(60,6)]
try:
    for n,f in jobs:
        S = shapes(n,f)
        lifted = fringe = done = 0
        for L in S:
            a,b = search(n,L)
            lifted += a
            fringe += b
            done += 1
            if b:
                break
        print("n,f,completed_shapes,total_shapes,lifted_admissible_records,no_saturated_witness:",
              n,f,done,len(S),lifted,fringe,flush=True)
        if fringe:
            break
except TimeoutError:
    print("budget stop; additionally completed shapes of current job:",n,f,done,"of",len(S),flush=True)
```
