```python
from math import gcd
from time import monotonic
import numpy as np

start = monotonic()
stats = dict(tested=0, polynomial=0, negative_B=0, missing_trivial=0,
             neighbors_effective=0, effective_hits=0)
best = None

def weights(N):
    if N <= 42:
        def visit(s, lo, parts):
            if len(parts) >= 2 and (s or gcd(*(a for a, r in parts)) == 1):
                yield s, parts
            for a in range(lo, s + 1):
                for r in range(1, s // a + 1):
                    yield from visit(s - r*a, a + 1, parts + ((a, r),))
        yield from visit(N, 2, ())
    else:
        for a in range(2, (N-1)//2 + 1):
            for b in range(a+1, N-a+1):
                coprime = gcd(a, b) == 1
                for r in range(1, (N-b)//a + 1):
                    rem = N-r*a
                    for u in range(1, rem//b + 1):
                        s = rem-u*b
                        if s or coprime:
                            yield s, ((a, r), (b, u))

def certify(N, s, parts):
    q = [1]*s + [a for a, r in parts for _ in range(r)]
    assert sum(q) == N and gcd(*q) == 1
    A = [0]*len(q)
    for k in range(N):
        residues = sum(k*a % N for a in q)
        assert residues % N == 0
        A[residues//N] += 1
    B = []
    for c in A:
        B.append(c - (B[-1] if B else 0))
    assert B.pop() == 0
    def conv(v, w):
        out = [0]*(len(v)+len(w)-1)
        for i, x in enumerate(v):
            for j, y in enumerate(w):
                out[i+j] += x*y
        return out
    identity = conv(A, [1,5,5,1])
    involution = conv(B, [1,0,6,0,1])
    assert len(identity) == len(involution)
    assert all((i-j)%2 == 0 for i,j in zip(identity,involution))
    T = [(i+j)//2 for i,j in zip(identity,involution)]
    U = [(i-j)//2 for i,j in zip(identity,involution)]
    ms = [m for m,(x,y) in enumerate(zip(T,U)) if x == 0 < y]
    assert min(T+U) >= 0 and ms
    print("CERTIFICATE:", dict(N=N, ones=s, nonunit_pairs=parts,
          dimension=len(q)+2, A=A, T=T, U=U,
          witnesses=[(m,identity[m],involution[m]) for m in ms]), flush=True)

def batch(N, F, candidates):
    global best
    h = np.broadcast_to(np.arange(N, dtype=np.int16), (len(candidates),N)).copy()
    for j in range(max(len(p) for s,p in candidates)):
        ar = np.array([p[j] if j<len(p) else (0,0) for s,p in candidates],
                      dtype=np.int16)
        h -= ar[:,1,None]*F[ar[:,0]]
    offsets = np.arange(len(candidates),dtype=np.int64)[:,None]*N
    A = np.bincount((offsets+h).ravel(), minlength=len(candidates)*N).reshape(-1,N)
    B = A.copy()
    B[:,1::2] *= -1
    np.cumsum(B,axis=1,out=B)
    B[:,1::2] *= -1
    assert np.all(B[:,-1] == 0)
    idx = np.flatnonzero(B.min(axis=1)<0)
    stats["negative_B"] += len(idx)
    if not len(idx):
        return False
    B = B[idx]
    T = np.zeros((len(idx),N+4),dtype=np.int64)
    U = np.zeros_like(T)
    for d,c in enumerate((1,3,8,3,1)):
        T[:,d:d+N] += c*B
    for d,c in enumerate((0,3,2,3)):
        U[:,d:d+N] += c*B
    target = (T==0)&(U>0)
    near = target[:,1:-1] & (U[:,:-2]>=0) & (U[:,2:]>=0)
    stats["missing_trivial"] += int(target.any(axis=1).sum())
    stats["neighbors_effective"] += int(near.any(axis=1).sum())
    for i in np.flatnonzero(target.any(axis=1)):
        low = int(min(T[i].min(),U[i].min()))
        s,p = candidates[idx[i]]
        if low >= 0:
            stats["effective_hits"] += 1
            certify(N,s,p)
            return True
        if best is None or low > best[0]:
            best = (low,N,s,p,np.flatnonzero(target[i]).tolist(),
                    [(int(m),int(T[i,m])) for m in np.flatnonzero(T[i]<0)],
                    [(int(m),int(U[i,m])) for m in np.flatnonzero(U[i]<0)])
    return False

def run():
    for N in range(4, 321, 2):  # Odd N cannot have A(-1)=0.
        k = np.arange(N,dtype=np.int32)
        F = (k[None,:]*np.arange(N+1)[:,None]//N).astype(np.int16)
        def mask(row):
            return int.from_bytes(np.packbits(row&1,bitorder="little").tobytes(),"little")
        parity = [mask(row) for row in F]
        kpar = mask(k)
        pending = []
        for s,p in weights(N):
            stats["tested"] += 1
            v = kpar
            for a,r in p:
                if r&1:
                    v ^= parity[a]
            if v.bit_count()*2 == N:
                stats["polynomial"] += 1
                pending.append((s,p))
                if len(pending) == 512:
                    if batch(N,F,pending):
                        return
                    pending.clear()
            if stats["tested"] % 16384 == 0 and monotonic()-start > 250:
                if pending and batch(N,F,pending):
                    return
                print("Stopped partway through N =",N)
                return
        if pending and batch(N,F,pending):
            return
        if N == 42 or N%40 == 0:
            print("Completed N =",N,stats,flush=True)
run()
print("Final counts:",stats)
print("Closest failed candidate (worst multiplicity, N, ones, pairs, degrees, negative T, negative U):",best)
```
