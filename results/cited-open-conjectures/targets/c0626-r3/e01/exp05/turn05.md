```python
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import defaultdict, Counter
from math import comb
from time import monotonic
import numpy as np

start = monotonic()
V = np.array(list(product(range(2), repeat=4)), dtype=np.int16)
T = np.array(list(product(range(9), repeat=4)), dtype=np.int16)
G = [tuple(map(int, (V[:,p] @ [8,4,2,1]) ^ f))
     for p in permutations(range(4)) for f in range(16)]
tail = np.indices((9,)*6, dtype=np.int8).sum(axis=0, dtype=np.int8)

# Reconstruct all allocations from the two surviving orientation classes.
def residual(o):
    I = [15-i if o>>i&1 else i for i in range(8)]
    W = 2*V[I]-1
    lhs = (T@W[:4]%9) @ [729,81,9,1]
    rhs = (-T@W[4:]%9) @ [729,81,9,1]
    buckets = defaultdict(list)
    for i,k in enumerate(lhs.tolist()):
        buckets[k].append(i)
    a,b = np.array([(i,j) for j,k in enumerate(rhs.tolist())
                    for i in buckets.get(k,())]).T
    X = np.column_stack((T[a],T[b]))
    assert len(X)==6561 and np.all(X@W%9==0)
    t = X.sum(axis=1)
    ok = (t<=36)&(t%2==0)
    Q = np.full((9,)*8, 99, dtype=np.uint8)
    Q[tuple(X[ok].T)] = (36-t[ok])//2
    for ax in range(8):
        np.minimum.accumulate(Q,axis=ax,out=Q)
    pieces = []
    for i,j in product(range(9),repeat=2):
        s = tail+i+j
        bad = (s>=34)&(s<=60)&(s%2==0)&(2*Q[i,j].astype(np.int16)+s>68)
        z = np.argwhere(bad).astype(np.int8)
        if len(z):
            pieces.append(np.column_stack((np.full(len(z),i,dtype=np.int8),
                                           np.full(len(z),j,dtype=np.int8),z)))
    U = np.concatenate(pieces)
    P = ((68-U.sum(axis=1))//2).astype(np.int8)
    C = 8-U
    for j in range(8):
        for e in range(1,9):
            ix = np.flatnonzero(C[:,j]>=e)
            if not len(ix): break
            key = list(U[ix].T)
            key[j] = key[j]+e
            C[ix[Q[tuple(key)]<=P[ix]-e],j] = e-1
    live = C.sum(axis=1)>=P
    U,P,C = U[live],P[live],C[live]
    del Q
    for j in range(8):
        rest = [k for k in range(8) if k!=j]
        for e in range(1,9):
            ix = np.flatnonzero(C[:,j]>=e)
            if not len(ix): break
            n = t-X[:,j]+e
            ok = (X[:,j]==9-e)&(n<=36)&(n%2==0)
            B = np.full((9,)*7,99,dtype=np.uint8)
            B[tuple(X[ok][:,rest].T)] = e+(36-n[ok])//2
            for ax in range(7):
                np.minimum.accumulate(B,axis=ax,out=B)
            C[ix[B[tuple(U[ix][:,rest].T)]<=P[ix]],j] = e-1
        live = C.sum(axis=1)>=P
        U,P,C = U[live],P[live],C[live]
    out = []
    for u,p,c in zip(U,P,C):
        # Enumerate unused capacity, whose sum is usually just 0 or 1.
        slack = int(sum(map(int,c))-p)
        for holes in combinations_with_replacement(range(8),slack):
            h = np.bincount(holes,minlength=8) if holes else np.zeros(8,dtype=int)
            y = c-h
            if np.any(y<0): continue
            M = [0]*16
            for j,v in enumerate(I):
                M[v],M[15-v] = int(u[j]+y[j]),int(y[j])
            assert sum(M)==68 and max(M)<=8
            out.append(tuple(M))
    return out

# Count indexed subsequences exactly. Halves of 34 terms have entries
# <= 2^34, and the final convolution uses arbitrary-precision integers.
def N36(M):
    seq = [v for v,c in enumerate(M) for _ in range(c)]
    def half(seq):
        A = np.zeros((35,9,9,9,9), dtype=np.int64)
        A[0,0,0,0,0] = 1
        for i,v in enumerate(seq,1):
            A[1:i+1] += np.roll(A[:i],tuple(V[v]),axis=(1,2,3,4))
        return A
    A,B = half(seq[:34]),half(seq[34:])
    for ax in range(1,5):
        B = B.take([0,8,7,6,5,4,3,2,1],axis=ax)
    assert A.sum()==B.sum()==2**34
    return int(np.sum(A[2:].astype(object)*B[2:][::-1].astype(object)))

classes = {}
for o,expected in [(3,48),(22,24)]:
    seqs = residual(o)
    assert len(seqs)==expected
    for M in seqs:
        orb = {tuple(M[i] for i in g) for g in G}
        classes[min(orb)] = len(orb)
print("q=9 residual full-profile orbits:",len(classes),flush=True)
for M,size in sorted(classes.items()):
    n = N36(M)
    print("orbit size, exact indexed N36, representative:",size,n,M,flush=True)
    if n==0:
        print("COUNTEREXAMPLE at q=9",flush=True)
        raise SystemExit
print("distinct residual profiles covered:",sum(classes.values()),flush=True)

# Also test the most concentrated stratum for EVERY ternary q>=9.
# Eight heavy vertices have multiplicity q-1, four further terms are
# distributed arbitrarily outside them. Start from q copies of each of
# four heavy vertices F. Exchange positive numbers of copies at each
# vertex of F for terms outside F with EXACTLY the same integer length
# and coordinate sums. The same exchange works for all q>=9.
# Base-64 digits encode (length, four coordinate sums) without collisions.
w = [int(64**4 + v@[64**3,64**2,64,1]) for v in V]
Hs = set(combinations(range(16),8))
orbits = []
while Hs:
    H = min(Hs)
    O = {tuple(sorted(g[i] for i in H)) for g in G}
    Hs -= O
    orbits.append((H,len(O)))
loss_grid = {r:np.array(list(product(range(1,r+1),repeat=4)),dtype=np.int64)
             for r in (1,2,3,4)}
gain_grid = {r:np.array([a for a in product(range(min(8,4*r)+1),repeat=4)
                          if sum(a)<=4*r],dtype=np.int64) for r in loss_grid}
wins = Counter()
res = 0
sample = None
for H,weight in orbits:
    light = sorted(set(range(16))-set(H))
    allocations = list(combinations_with_replacement(light,4))
    covers = defaultdict(int)
    for i,z in enumerate(allocations):
        sums = {0}
        for v in z:
            sums |= {s+w[v] for s in sums}
        for s in sums:
            covers[s] |= 1<<i
    live = (1<<len(allocations))-1
    for r in loss_grid:
        before = live.bit_count()
        for F in combinations(H,4):
            J = sorted(set(H)-set(F))
            losses = (loss_grid[r]@[w[i] for i in F]).tolist()
            gains = set((gain_grid[r]@[w[i] for i in J]).tolist())
            for s,covered in covers.items():
                if live & covered and any(x-s in gains for x in losses):
                    live &= ~covered
            if not live: break
        wins[r] += weight*(before-live.bit_count())
        if not live: break
    res += weight*live.bit_count()
    if live and sample is None:
        sample = H,allocations[(live & -live).bit_length()-1]
total = comb(16,8)*comb(11,4)
assert sum(wins.values())+res==total
print("all-q concentrated test: heavy-support orbits, profiles per q:",len(orbits),total)
print("exact exchange covers by maximum permitted loss:",sorted(wins.items()))
print("not covered by these exchanges:",res,"first residual:",sample)
print("seconds:",round(monotonic()-start,1))
```
