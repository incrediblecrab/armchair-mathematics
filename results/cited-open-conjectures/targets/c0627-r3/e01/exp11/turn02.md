```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
from math import comb
import numpy as np

# Can a degree-5 closed walk from the m=2 search be extended to every m
# by inserting an ordinary degree-3 self-loop at either of its endpoints?
H = np.array([(a,b,(-a-b)%3) for a,b in product(range(3), repeat=2)])
cols = [(a,b,(1-a-b)%3) for a,b in product(range(3), repeat=2)]
twists = {}
for cc in product(cols, repeat=3):
    u = np.array(cc).T
    a,b,c = u.tolist()
    det = sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
    if det % 3:
        h = H @ u.T % 3
        p = tuple((3*h[:,0]+h[:,1]).tolist())
        if p not in twists:
            twists[p] = [u.tolist(),0]
        twists[p][1] += 1
assert len(twists) == 48 and {v[1] for v in twists.values()} == {9}
P = np.array(list(twists))
Pinv = np.argsort(P,axis=1)

@lru_cache(None)
def selections(sorted_b):
    x = np.indices(tuple(n+1 for n in sorted_b),dtype=np.int16).reshape(9,-1)
    s = x.sum(axis=0,dtype=np.int16)
    ok = s%3 == 0
    return x[:,ok], (s[ok]//3)*81

def support(b):
    x,off = selections(tuple(sorted(b)))
    x = x[np.argsort(np.argsort(b,kind="stable"))]
    r = 3*((x[0]+x[1]+x[2])%3)+(x[3]+x[4]+x[5])%3
    c = 3*((x[0]+x[3]+x[6])%3)+(x[1]+x[4]+x[7])%3
    t = np.zeros(486,dtype=bool)
    t[off+9*r+c] = True
    return t.reshape(6,9,9)

trees = []
for edges in combinations(range(9),5):
    reach = {0}
    for _ in range(5):
        for e in edges:
            i,j = e//3,3+e%3
            if i in reach or j in reach:
                reach.update((i,j))
    if len(reach)==6:
        trees.append(tuple(2*int(i in edges) for i in range(9)))
assert len(trees)==81
td = np.stack([support(D)[3::-1] for D in trees])

def pack(t):
    bits = t.reshape(*t.shape[:-3],324)
    padded = np.zeros((*bits.shape[:-1],384),dtype=bool)
    padded[...,:324] = bits
    return np.packbits(padded,axis=-1).view(np.uint64)

W = pack(np.stack([td[:,:,p,:].swapaxes(-1,-2) for p in P]))
assert W.shape == (48,81,6)

perms = list(permutations(range(3)))
rows = [[(i,j,n-i-j) for i in range(n+1) for j in range(n-i+1)] for n in range(16)]
def ordinary_reps():
    for s in range(16):
        for t in range(16-s):
            for a,b,c in product(rows[s],rows[t],rows[15-s-t]):
                if a <= b <= c:
                    R = (a,b,c)
                    O = {tuple(sorted(tuple(r[i] for i in p) for r in R)) for p in perms}
                    if R == min(O):
                        yield a+b+c,len(O)*len(set(permutations(R)))

tested = failed = bounded_tested = bounded_failed = 0
by_max = Counter()
examples = []
def evaluate(batch):
    global tested,failed,bounded_tested,bounded_failed
    B = np.stack([support(A)[2:6] for A,_ in batch])
    # L[b,p,r] means that state r is fixed by an available degree-3
    # transition: the untwisted terminal column state must be p^{-1}(r).
    L = B[:,1,np.arange(9)[None,:],Pinv]
    assert L.shape==(len(batch),48,9)
    Lend = np.take_along_axis(L,np.broadcast_to(P,L.shape),axis=2)
    anchor = L[:,:,:,None] | Lend[:,:,None,:]
    Z = pack(B[:,None] & anchor[:,:,None])
    good = np.any(Z[:,:,None,:] & W[None,:,:,:],axis=-1)
    bad_per_A = (~good).sum(axis=(1,2))
    for j,(A,n) in enumerate(batch):
        total = n*432*81
        misses = int(bad_per_A[j])*9*n
        tested += total
        failed += misses
        if max(A)<=2:
            bounded_tested += total
            bounded_failed += misses
        if misses:
            by_max[max(A)] += misses
            if len(examples)<8:
                ip,it = np.argwhere(~good[j])[0]
                examples.append((A,trees[it],twists[tuple(P[ip])][0],int(bad_per_A[j])))

batch = []
for obj in ordinary_reps():
    batch.append(obj)
    if len(batch)==32:
        evaluate(batch)
        batch = []
if batch:
    evaluate(batch)
assert tested==comb(23,8)*432*81
print("m=2 parameter triples tested; without one-loop extension:",tested,failed)
print("A entrywise <=2: tested; without extension:",bounded_tested,bounded_failed)
print("without extension by largest ordinary capacity:",sorted(by_max.items()))
print("examples lacking this sufficient condition (A,D,U,#failed restricted-action/tree pairs for A):",examples)
```
