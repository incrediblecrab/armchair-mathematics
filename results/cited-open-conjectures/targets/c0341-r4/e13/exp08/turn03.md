```python
from itertools import product
from functools import reduce
from operator import or_
import numpy as np
import time

# Compute parity distances on the compressed disk. Internal vertices of
# a direct hub-hub segment are all private. Any shorter odd closed walk
# contains a shorter simple odd cycle, so concatenations need not be simple.
def grow(w=()):
    if len(w) == 6:
        yield w
        return
    for e in (range(2,15,2) if not w else (14-w[-1],16-w[-1])):
        if 2 <= e <= 14:
            yield from grow(w+(e,))
raw = np.array(list(grow()), dtype=np.int16)
def dist(W, shift, p):
    D = np.full((len(W),len(W)), 5 if shift and p else 100, dtype=np.int16)
    for i,j in product(range(6),repeat=2):
        d = (shift+j-i)%15
        for a,b in product(range(2),repeat=2):
            u = 15-W[:,i] if a else W[:,i]
            v = 15-W[:,j] if b else W[:,j]
            r = d if (d+a+b)%2 == p else 15-d
            np.minimum(D, u[:,None]+v[None,:]+r, out=D)
    return D
W = raw[dist(raw,0,1).diagonal() >= 15]
n = len(W)
D = [dist(W,5,p) for p in (0,1)]
both = D[0]+D[1] >= 15
legal = both[:,:,None] & both[None,:,:] & both.T[:,None,:]
for p,q in product(range(2),repeat=2):
    legal &= D[p][:,:,None]+D[q][None,:,:]+D[1^p^q].T[:,None,:] >= 15
N = int(legal.sum())
assert (n,N) == (170,2498345)

# The five laws are permuted by every twist. Test EACH law on ALL
# legal triples, so that success gives actual matching full rim laws.
def gap(m):
    return 32767 ^ (m|(m>>1)|((m&1)<<14))
stable = [m for m in range(32768) if not m&((m>>1)|((m&1)<<14))]
mx = {gap(m):m for m in stable if m.bit_count()==7}
sx = {gap(m):m for m in stable if m.bit_count()==6}
H = np.array([h for h in range(8192) if h.bit_count()==6])
pc = np.array([h.bit_count() for h in range(8192)],dtype=np.int8)
comp = pc[H[:,None] & H[None,:]] <= 2
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
CB = [pack(row) for row in comp]
CJ = [np.flatnonzero(row).tolist() for row in comp]
def laws(j):
    g = sum(1<<((j+5*t)%15) for t in range(3))
    masks = [sx[g]]+[mx[1<<e] for e in range(15) if not (g>>e)&1]
    rim = np.array([sum(((m>>v)&1)<<i for i,m in enumerate(masks))
                    for v in range(15)])
    assert np.all(pc[rim]==6)
    return rim

def sweep(j):
    rim = laws(j)
    z = pc[H[:,None] & rim]
    fits = []
    for h in range(3):
        v = z[:,(5*h+np.arange(6))%15]
        l = 6-W//2
        fits.append(((v[:,None,:]>=l)&(v[:,None,:]<=l+1)).all(axis=2))
    R0,R1 = [[np.flatnonzero(row).tolist() for row in f] for f in fits[:2]]
    B2 = [pack(col) for col in fits[2].T]
    # One bit per triple, spaced one BYTE apart for cheap conversion.
    need = [int.from_bytes(a.tobytes(),"little") for a in legal]
    order = sorted(range(len(H)),key=lambda i:-len(R0[i]))
    used = 0
    for i in order:
        todo = [w for w in R0[i] if need[w]]
        if not todo:
            continue
        used += 1
        wanted = reduce(or_,(need[w] for w in todo))
        # Given hub0=i and word1=w, ks[w] comprises exactly those
        # hub2 sets compatible with i and SOME permitted hub1 set.
        ks = [0]*n
        for t in CJ[i]:
            nb = CB[t]
            for w in R1[t]:
                ks[w] |= nb
        ks = [x & CB[i] for x in ks]
        if wanted.bit_count() > n*n//8:
            hits = b"".join(bytes(bool(k & b) for b in B2) if k else bytes(n)
                            for k in ks)
        else:
            hits = bytearray(n*n)
            loc = np.frombuffer(wanted.to_bytes(n*n,"little"),dtype=np.uint8)
            for x in np.flatnonzero(loc).tolist():
                u,v = divmod(x,n)
                hits[x] = bool(ks[u] & B2[v])
        keep = ~int.from_bytes(hits,"little")
        for w in todo:
            need[w] &= keep
        if not any(need):
            break
    misses = sum(x.bit_count() for x in need)
    first = None
    if misses:
        a = next(a for a,r in enumerate(need) if r)
        r = need[a]
        b,c = divmod(((r & -r).bit_length()-1)//8,n)
        first = W[[a,b,c]].tolist()
    return misses,first,used

print("triangle legal ordered triples:",N,flush=True)
for j in range(5):
    t = time.monotonic()
    miss,first,used = sweep(j)
    print("gap shift",j,"exactly extendible",N-miss,"uncovered",miss,
          "first uncovered",first,"hub0 sets processed",used,
          "seconds",round(time.monotonic()-t,1),flush=True)
```
