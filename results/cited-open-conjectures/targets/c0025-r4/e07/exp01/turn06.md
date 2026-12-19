```python
from collections import Counter
import itertools
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

N = 3265920
p = 3**np.arange(6,dtype=np.int64)
b = 729**np.arange(6,dtype=np.int64)
V = (np.arange(729)[:,None]//p%3).astype(np.int16)
neg = ((-V%3)@p).astype(np.int16)
I = np.eye(6,dtype=np.int16)
J = I+np.ones_like(I)
Ji = (2*I-J)%3
B = np.column_stack((I,-np.ones(6,dtype=np.int16)))%3
def pack(R):
    return np.where((R[...,0]>neg[R[...,0]])[...,None],neg[R],R)@b
def unpack(K):
    return (np.asarray(K)[...,None]//b%729).astype(np.int16)
def mat(K):
    return V[unpack(K)]
def key(M):
    return pack((M%3)@p)
def inv(M):
    return (J@M.T@Ji)%3
def right(M):
    return ((V@M%3)@p).astype(np.int16)
def conjugate(K,g):
    return key((inv(g)@mat(K)%3)@g)
def refl(Y,r):
    return (Y+((Y@r)*int(r@r)%3)[:,None]*r)%3
w,v = (np.array(r,dtype=np.int16) for r in ([1,2,0,0,0,0,0],[1,1,1,1,2,0,0]))
G = [B[:,[1,2,3,4,5,6]],B[:,[1,2,0,3,4,5]],refl(refl(B,w),v)[:,:6]]
idkey = int(key(I))

def orbit(k,steps):
    seen = front = np.array([k],dtype=np.int64)
    while len(front):
        u = np.unique(np.concatenate([op(front) for op in steps]))
        front = np.setdiff1d(u,seen,assume_unique=True)
        seen = np.union1d(seen,front)
    return seen
def close(gs):
    return orbit(idkey,[lambda x,t=right(mat(k)): pack(t[unpack(x)]) for k in gs])
T = orbit(22102791104213734,[lambda x,g=g:conjugate(x,g) for g in G])
assert len(T)==2835
V7 = np.column_stack((V,-V.sum(axis=1)%3))
pts = np.flatnonzero((np.arange(729)<neg)&((V7*V7).sum(axis=1)%3==0))
lookup = np.full(729,-1,dtype=np.int16)
lookup[pts] = lookup[neg[pts]] = np.arange(len(pts))
def permarr(k):
    return lookup[right(mat(k))[pts]]
def perm(k):
    arr = permarr(k)
    assert np.array_equal(np.sort(arr),np.arange(112))
    return Permutation(arr.tolist())
assert PermutationGroup([perm(key(g)) for g in G]).order()==N

evens = [B[:,pi[:6]] for pi in itertools.permutations(range(7))
         if sum(pi[i]>pi[j] for i in range(7) for j in range(i+1,7))%2==0]
for r in (5,7):
    cyc = list(range(1,r))+[0]+list(range(r,7))
    A = B[:,cyc[:6]]
    a = int(key(A))
    P = set()
    q = I.copy()
    for _ in range(r):
        P.add(int(key(q)))
        q=q@A%3
    normal = [g for g in evens if int(conjugate(a,g)) in P]
    assert len(normal)==(20 if r==5 else 21)
    nperm = np.array([np.searchsorted(T,conjugate(T,g)) for g in normal])
    assert all(np.array_equal(np.sort(z),np.arange(len(T))) for z in nperm)
    reps = np.flatnonzero(nperm.min(axis=0)==np.arange(len(T)))
    pa = perm(a)
    signatures = set()
    records = []
    tally = Counter()
    for ti in reps:
        t = int(T[ti])
        h = int(PermutationGroup([pa,perm(t)]).order())
        tally[h]+=1
        if h==N:
            continue
        S = close([a,t])
        assert len(S)==h
        inds = np.searchsorted(T,np.intersect1d(T,S,assume_unique=True))
        im = np.sort(nperm[:,inds],axis=1)
        sig = min(row.astype("<u2").tobytes() for row in im)
        if sig in signatures:
            continue
        signatures.add(sig)
        good = np.flatnonzero(np.all(im==inds,axis=1))
        # N_G(S)=S*(N_G(P) intersect N_G(S)) by Sylow conjugacy in S.
        extra = [int(key(normal[j])) for j in good]
        H = np.unique(np.concatenate([pack(right(normal[j])[unpack(S)]) for j in good]))
        gs = np.array([a,t]+extra,dtype=np.int64)
        assert np.array_equal(close(gs),H)
        records.append((h,H,gs))
    print("r",r,"pair-orbit tally by EXACT generated order",dict(sorted(tally.items())),flush=True)

    # For two overgroups of P, testing conjugates by N_G(P) suffices for containment.
    # Also test the degree-112 parabolic explicitly, since its 5,2 pairs need not generate it.
    maxima = []
    for i,(h,H,gs) in enumerate(records):
        if any(all(permarr(z)[j]==j for z in gs) for j in range(112)):
            continue
        conjgens = np.array([conjugate(gs,g) for g in normal])
        if any(len(K)>len(H) and np.any(np.all(np.isin(conjgens,K),axis=1))
               for _,K,_ in records):
            continue
        if any(len(K)==len(H) and np.any(np.all(np.isin(conjgens,K),axis=1))
               for _,K,_ in maxima):
            continue
        maxima.append((h,H,gs))
    for h,H,gs in maxima:
        print("r",r,"maximal survivor |S|",h,"|N_G(S)|",len(H),"degree",N//len(H),
              "generators of normalizer",gs.tolist(),flush=True)
    print("r",r,"surviving degrees",sorted(N//len(H) for _,H,_ in maxima),flush=True)
```
