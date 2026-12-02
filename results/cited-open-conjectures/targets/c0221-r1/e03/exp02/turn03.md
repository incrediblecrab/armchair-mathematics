```python
from functools import lru_cache
from itertools import combinations
import numpy as np

p = 65537

@lru_cache(None)
def comp(d,n):
    if n == 1:
        return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

def canon(w):
    a,b = tuple(sorted(w[:3])),tuple(sorted(w[3:]))
    return (a+b,int(a!=b)) if a<=b else (b+a,-1)

@lru_cache(None)
def reps(a,b):
    S = set()
    for x in comp(a,6):
        for y in comp(b,6):
            w,s = canon(tuple(8*i+j for i,j in zip(x,y)))
            if s: S.add(w)
    return sorted(S)

def piv(A):
    M = A.copy()%p
    ids = list(range(len(M)))
    I,J = [],[]
    det = 1
    for j in range(M.shape[1]):
        k = len(I)
        hits = np.flatnonzero(M[k:,j])
        if not len(hits): continue
        i = k+int(hits[0])
        if i!=k:
            M[[k,i]] = M[[i,k]]
            ids[k],ids[i] = ids[i],ids[k]
        v = int(M[k,j])
        det = det*v%p
        I.append(ids[k]); J.append(j)
        h = k+1+np.flatnonzero(M[k+1:,j])
        if len(h):
            mult = M[h,j]*pow(v,-1,p)%p
            M[h,j:] = (M[h,j:]-mult[:,None]*M[k,j:])%p
    return I,J,det

def solve(B,D):
    R = np.column_stack((B,D))%p
    for j in range(len(B)):
        i = j+int(np.flatnonzero(R[j:,j])[0])
        if i!=j: R[[i,j]] = R[[j,i]]
        R[j,j:] = R[j,j:]*pow(int(R[j,j]),-1,p)%p
        h = np.flatnonzero(R[:,j])
        h = h[h!=j]
        R[h,j:] = (R[h,j:]-R[h,j,None]*R[j,j:])%p
    return R[:,len(B):]

def certificate(a,b,scale):
    W = reps(a,b)
    ind = {w:i for i,w in enumerate(W)}
    P = 9*np.eye(len(W),dtype=np.int64)
    for i,w in enumerate(W):
        for j,k in combinations(range(6),2):
            z = list(w)
            z[j],z[k] = z[k],z[j]
            u,s = canon(z)
            if s: P[i,ind[u]] -= s
    H = P[:,piv(P)[1]]
    assert np.array_equal(P@P,6*P) and 6*H.shape[1]==P.trace()
    U,V,labels = [],[],[]
    for dx in range(a+1):
        for dy in range(b+1):
            if dx+dy==0: continue
            for w in reps(a-dx,b-dy):
                r = np.zeros(H.shape[1],dtype=np.int64)
                t = r.copy()
                for j,e in enumerate(w):
                    z = list(w)
                    z[j] += 8*dx+dy
                    u,s = canon(z)
                    if s:
                        h = s*H[ind[u]]
                        r += h
                        t += (e//8+e%8)*h
                U.append(r); V.append(t); labels.append((dx,dy,w))
    U,V = np.array(U),np.array(V)
    I,J,det = piv(U)
    f, = sorted(set(range(H.shape[1]))-set(J))
    S = solve(U[np.ix_(I,J)],np.column_stack((-U[I,f],-V[I,:])))
    v = np.zeros(H.shape[1],dtype=np.int64)
    v[J],v[f] = S[:,0],1
    T = np.zeros((len(v),len(v)),dtype=np.int64)
    T[J,:] = S[:,1:]
    hist = [v]
    for _ in range(7):
        hist.append(T@hist[-1]%p)
    L = np.column_stack(hist[:7])
    I7,J7,_ = piv(L)
    assert len(J7)==7
    c = solve(L[I7,:],-hist[7][I7])[:,0]
    assert not np.any((L@c+hist[7])%p)
    h = np.r_[1,c[::-1]]
    N = np.column_stack([L[:,:d+1]@h[d::-1]%p for d in range(7)])
    N = (scale*N+p//2)%p-p//2
    # From here, check the lift over Z, without modular reduction.
    E,G,Z = U.astype(object),V.astype(object),N.astype(object)
    R,S = E@Z,G@Z
    assert not np.any(np.column_stack((R[:,0],R[:,1:]+S[:,:-1],S[:,-1])))
    assert N[f,0]==scale
    i = int(np.flatnonzero(S[:,0])[0])
    print("weight",(a,b),"shape",U.shape,"classical minor mod 65537",det,
          "zero-based free projected column",f,
          "free-coordinate polynomial (ascending)",N[f,:].tolist(),
          "max absolute coefficient",np.max(abs(N)),
          "first nonzero entry of A1 v0: row label",labels[i],"value",S[i,0],
          "integer coefficient identities checked",8*len(U),flush=True)

for a,b,scale in [(7,1,36),(4,4,12)]:
    certificate(a,b,scale)
```
