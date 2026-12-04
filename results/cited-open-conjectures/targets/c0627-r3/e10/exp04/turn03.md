```python
import numpy as np
from itertools import product

# Keep both height coordinates arbitrary. For a dual plane with directions
# a,b,a+b,a-b, each base mask is killed by one direction, or by all four.
# Thus 3*N21 = C[a]+C[b]+C[a+b]+C[a-b]-W, with indexed weights.
P = np.array([*product(range(2), repeat=4), (0,0,0,0)], dtype=np.int16)
n = len(P)
piv = [0,8,4,2,1]
free = [i for i in range(n) if i not in piv]
d = len(free)
powers = 3**np.arange(d, dtype=np.int32)
ids = np.arange(3**d, dtype=np.int32)
V = ((ids[:,None] // powers) % 3).astype(np.int16)
B = np.zeros((d,n), dtype=np.int16)
B[:,free] = np.eye(d, dtype=np.int16)
B[:,piv[0]] = (P[free].sum(axis=1)-1) % 3
B[:,piv[1:]] = -P[free] % 3
assert not np.any(B@P % 3) and not np.any(B.sum(axis=1) % 3)
U = V@B % 3
neg = (-V % 3) @ powers
dirs = ids[ids < neg]
ix = np.flatnonzero(U.sum(axis=1)==21)
T = U[ix]
del U
weights = 1 << (T==1).sum(axis=1, dtype=np.int64)
t = V[:729,:6]
tab = (((t[:,None,:]+t[None,:,:]) % 3) @ powers[:6]).astype(np.int32)
def add(a,b):
    return tab[a%729,b%729] + 729*tab[a//729,b//729]

def hyperplanes(w):
    a, b = w.copy(), np.zeros_like(w)
    for j in range(d):
        sh = (-1,3,3**j)
        x,y,z = np.moveaxis(a.reshape(sh),1,0)
        X,Y,Z = np.moveaxis(b.reshape(sh),1,0)
        a = np.stack((x+y+z,x-Y+Z-z,x+Y-y-Z),axis=1).ravel()
        b = np.stack((X+Y+Z,X+y-Y-z,X-y+z-Z),axis=1).ravel()
    c = w.sum()+2*a-b
    assert np.all(c%3==0)
    return c//3

def replay(G,s):
    a = np.zeros((22,)+(3,)*6,dtype=np.int64)
    a[(0,)*7] = 1
    for i,g in enumerate(G):
        for _ in range(1 if i==s else 2):
            a[1:] += np.roll(a[:-1],tuple(g),axis=(1,2,3,4,5,6))
    return int(a[(21,)+(0,)*6])

# Permutations of the four cube coordinates fix the repeated fibre. The
# singleton lies in that fibre or at Hamming distance 1,2,3,4 from it.
for s in (0,1,3,7,15):
    ok = T[:,s] <= 1
    w = np.zeros(len(ids), dtype=np.int64)
    w[ix[ok]] = weights[ok] >> (T[ok,s]==1).astype(np.int64)
    C = hyperplanes(w)
    W = int(w.sum())
    assert C[0]==W and np.array_equal(C,C[neg])
    order = dirs[np.argsort(C[dirs],kind="stable")]
    vals = C[order]
    # Include height maps of ranks zero and one as well.
    best = int(vals[0])
    winner = (int(order[0]),0)
    pairs, rows = 0,0
    for i,ai in enumerate(order):
        ci = int(vals[i])
        if 4*ci >= W+3*best:
            break
        # A strictly better plane must have two cheapest directions i,j
        # with ci+3*cj < W+3*best. Only these pairs need examination.
        end = int(np.searchsorted(vals,(W+3*best-ci-1)//3,side="right"))
        bs = order[i+1:end]
        if not len(bs):
            continue
        rows += 1
        pairs += len(bs)
        nums = ci+C[bs]+C[add(ai,bs)]+C[add(neg[ai],bs)]-W
        j = int(np.argmin(nums))
        v = int(nums[j])
        assert v>=0 and v%3==0
        if v//3 < best:
            best, winner = v//3, (int(ai),int(bs[j]))
    H = np.zeros((n,2),dtype=np.int16)
    H[free,:] = V[list(winner)].T
    direct = replay(np.column_stack((P,H)),s)
    assert direct==best
    print("cube+extra singleton",s,"retained",int(ok.sum()),"W",W,
          "one-row min",int(vals[0]),"two-row exact min",best,
          "cheapest rows tested",rows,"pairs",pairs,
          "height rows",[''.join(map(str,h)) for h in H.T],
          "indexed replay",direct,flush=True)
```
