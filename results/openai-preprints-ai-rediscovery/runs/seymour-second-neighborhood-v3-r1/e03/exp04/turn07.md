```python
import time
import numpy as np
from itertools import product, permutations, combinations
from functools import lru_cache

start = time.monotonic()
pairs = [(0, 1), (0, 2), (1, 2)]

def lift(B):
    L = np.zeros_like(B)
    for i, j in pairs:
        k = 3-i-j
        x, y = B[:, i, j], B[:, j, i]
        both = np.minimum(x, y) > np.maximum(B[:, i, i], B[:, j, j])
        L[:, k, i] = both | (x <= y)
        L[:, k, j] = both | (y <= x)
    return L

def feasible(D):
    a,b,c = D[:,0,:].T
    d,e,f = D[:,1,:].T
    g,h,k = D[:,2,:].T
    assert np.maximum.reduce([b,c,d,f,g,h]).max(initial=0) <= 0
    # With positive diagonal, a nonpositive 2x2 principal minor gives a
    # two-row dual. Otherwise adj(D) >= 0 has positive diagonal, and
    # adj(D) D = det(D) I gives the criterion in either direction.
    return (np.minimum.reduce([a,e,k]) <= 0) | (a*(e*k-f*h)-b*(d*k-f*g)+c*(d*h-e*g) <= 0)

def residual_degrees(p):
    m = (p-1)//2
    E = np.array([(a,b) for a in range(p+1) for b in range(p+1-a)], dtype=np.int32)
    n = (m+1)**3 * len(E)**3
    result, seen = [], set()
    for lo in range(0,n,32768):
        t = np.arange(lo,min(lo+32768,n))
        B = np.empty((len(t),3,3),dtype=np.int32)
        for i in range(3):
            B[:,i,i] = t % (m+1)
            t //= m+1
        for i,j in pairs:
            B[:,i,j],B[:,j,i] = E[t % len(E)].T
            t //= len(E)
        U = np.empty_like(B)
        for i,j in product(range(3),repeat=2):
            x = B[:,i,j]
            v = 2*x if i == j else np.where(x>0,np.minimum(p,x+np.maximum(B[:,i,i],B[:,j,j])),0)
            for k in range(3):
                u,w = B[:,i,k],B[:,k,j]
                v = np.maximum(v,np.where((u>0)&(w>0),np.minimum(p,u+w-1),0))
            U[:,i,j] = 2*x-v
        for b in B[~feasible(lift(B) @ U)]:
            if tuple(b.flat) in seen:
                continue
            orbit = {tuple(b[np.ix_(perm,perm)].flat) for perm in permutations(range(3))}
            seen.update(orbit)
            result.append((b.copy(),len(orbit)))
    return result

def unrestricted(Q):
    C = np.vstack((-np.eye(3,dtype=np.int32),Q.T))
    for i,j in combinations(range(6),2):
        v = np.cross(C[i],C[j])
        v *= np.sign(v.sum())
        if v.sum()>0 and (C @ v <= 0).all():
            return v.tolist()
    return None

def run(p):
    cases = residual_degrees(p)
    full = 2**p-1
    pc = np.array([a.bit_count() for a in range(full+1)],dtype=np.int32)
    R = np.array([[((a<<d)|(a>>(p-d))) & full for a in range(full+1)] for d in range(p)],dtype=np.uint8)
    M = [[sum(1<<((d*g)%p) for d in range(p) if a>>d&1) for a in range(full+1)] for g in range(p)]
    add = np.zeros((full+1,full+1),dtype=np.uint8)
    for a in range(1,full+1):
        bit = a & -a
        add[a] = add[a^bit] | R[bit.bit_length()-1]
    intern = [[a for a in range(full+1) if pc[a]==s and not a&1 and not a&M[-1][a]]
              for s in range((p+1)//2)]
    edge = {}
    for a,b in product(range(full+1),repeat=2):
        if a&M[-1][b]:
            continue
        if any((R[t,a],R[-t,b]) < (a,b) for t in range(1,p)):
            continue
        edge.setdefault((pc[a],pc[b]),[]).append((a,b))
    edge = {k:np.array(v,dtype=np.uint8) for k,v in edge.items()}

    @lru_cache(None)
    def internal_reps(s,t,u):
        out, seen = [], set()
        for v in product(intern[s],intern[t],intern[u]):
            if v not in seen:
                orbit = {tuple(M[g][a] for a in v) for g in range(1,p)}
                seen.update(orbit)
                out.append((*v,len(orbit)))
        return np.array(out,dtype=np.uint8)

    def gaps(A,unaligned):
        Q = np.empty(A.shape,dtype=np.int32)
        for i in range(3):
            a = A[:,i,i]
            v = a | add[a,a]
            for j in range(3):
                if i != j:
                    v |= add[A[:,i,j],A[:,j,i]]
            Q[:,i,i] = 2*pc[a]-pc[v]
            for j in range(3):
                if i == j:
                    continue
                k = 3-i-j
                x = A[:,i,j]
                direct = x | add[a,x] | add[x,A[:,j,j]]
                third = add[A[:,i,k],A[:,k,j]]
                size = np.maximum(pc[direct],pc[third]) if unaligned else pc[direct|third]
                Q[:,i,j] = 2*pc[x]-size
        return Q

    cnt = [0]*4
    examples = {}
    complete = True
    for case,(B,layer_mult) in enumerate(cases):
        if time.monotonic()-start > 260:
            complete = False
            break
        I = internal_reps(*B.diagonal())
        E = [edge[B[i,j],B[j,i]] for i,j in pairs]
        active = sum(any(0<z<p for z in (B[i,j],B[j,i])) for i,j in pairs)
        # Fixing offsets independently on <=2 nonconstant pairs uses vertex
        # translations on a forest. With all 3 nonconstant, retain one shift.
        shifts = p if active == 3 else 1
        factor = layer_mult * p**min(active,2)
        L = lift(B[None])[0]
        size = len(I)*len(E[0])*len(E[1])*len(E[2])
        for lo in range(0,size,16384):
            t = np.arange(lo,min(lo+16384,size))
            A = np.empty((len(t),3,3),dtype=np.uint8)
            for e,(i,j) in zip(E,pairs):
                A[:,i,j],A[:,j,i] = e[t % len(e)].T
                t //= len(e)
            v = I[t]
            for i in range(3):
                A[:,i,i] = v[:,i]
            weight = v[:,3].astype(np.int64)*factor
            if shifts > 1:
                # The diagonal ball is shift-invariant. In an off-diagonal
                # ball both component sizes are invariant, but their overlap
                # can depend on the residual shift. Bound it before expanding.
                ok = feasible(L @ gaps(A,True))
                cnt[0] += int(weight[ok].sum())*shifts
                A,weight = A[~ok],weight[~ok]
            if not len(A):
                continue
            a,b = A[:,1,2].copy(),A[:,2,1].copy()
            for s in range(shifts):
                A[:,1,2],A[:,2,1] = R[s,a],R[-s,b]
                Q = gaps(A,False)
                ok = feasible(L @ Q)
                cnt[1] += int(weight[ok].sum())
                for u in np.flatnonzero(~ok):
                    key = tuple(Q[u].flat)
                    if key not in examples:
                        examples[key] = (unrestricted(Q[u]), A[u].tolist(), L.tolist())
                    cnt[2 if examples[key][0] is not None else 3] += int(weight[u])
    if complete:
        expected = {3:1512,5:9452000,7:129329527488}[p]
        assert sum(cnt)==expected,(sum(cnt),expected)
    print("p",p,"canonical residual degree patterns",len(cases),
          "completed",len(cases) if complete else case,
          "labelled residual counts [shift-invariant lift, exact lift, unrestricted only, no dual]",
          cnt,flush=True)
    for missing in (False,True):
        for key,(y,A,L) in examples.items():
            if (y is None) == missing:
                print("example: Q",np.array(key).reshape(3,3).tolist(),"offset masks",A,
                      "lift rows",L,"unrestricted dual",y,flush=True)
                break

for p in (3,5,7):
    run(p)
```
