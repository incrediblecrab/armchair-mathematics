```python
from itertools import permutations
import numpy as np

E = tuple(range(5))
S = list(permutations(E))
A = [p for p in S if sum(p[i] > p[j] for i in E for j in range(i+1, 5)) % 2 == 0]
def mul(p, q):
    return tuple(p[i] for i in q)
inv = {p: tuple(p.index(i) for i in E) for p in S}
def conj(x, g):
    return mul(g, mul(x, inv[g]))

# Lift every residue, not just residues with symmetric representatives.
jobs = [
    ((0,2,1,4,3), [(0x497,1),(0x7f7,4),(0x1573,2),(0x37f7,1),(0x28c,2),(0x9,4)]),
    ((0,1,3,4,2), [(0x36ff,4),(0x5176,2),(0x6e43,8),(0x33b8f,0),(0x75ffe,8)])
]
def reduction_tables(cols, n):
    piv, kernel = {}, [0]
    for j,c in enumerate(cols):
        h = 1 << j
        while c and (i := c.bit_length()-1) in piv:
            a,b = piv[i]
            c,h = c^a,h^b
        if c:
            piv[c.bit_length()-1] = (c,h)
        else:
            kernel += [a^h for a in kernel]
    images = []
    for i in range(n+1):
        c,h = 1 << i,0
        for k in sorted(piv, reverse=True):
            if (c >> k) & 1:
                a,b = piv[k]
                c,h = c^a,h^b
        images.append((c << n) | h)
    split = (n+1)//2
    def tab(seq):
        a = [0]
        for c in seq:
            a += [v^c for v in a]
        return np.array(a, dtype=np.int64)
    return split, tab(images[:split]), tab(images[split:]), np.array(kernel,dtype=np.int64)

for g0,reps in jobs:
    K = sorted({conj(g0,g) for g in A})
    idx = {x:i for i,x in enumerate(K)}
    n = len(K)
    T = np.array([[idx[conj(x,y)] for y in K] for x in K],dtype=np.int64)
    pre = np.argsort(T,axis=0)
    inds = np.arange(n,dtype=np.int64)
    powers = 1 << inds
    def sq(U):
        # pre[z,y] is the unique x with x triangleleft y = z.
        return np.einsum('bzy,by->bz', U[:,pre], U, optimize=False)
    for mask,expected4 in reps:
        v = (mask >> inds) & 1
        cols = []
        for j in range(n):
            c = (1 << j) | (1 << n)
            for i in np.flatnonzero(v):
                c ^= (1 << int(T[i,j])) ^ (1 << int(T[j,i]))
            cols.append(c)
        split,low,high,kernel = reduction_tables(cols,n)
        U = v.reshape(1,n)
        counts = [1]
        hits = set()
        for k in range(1,25):
            M = 1 << k
            children = []
            for start in range(0,len(U),256):
                V = U[start:start+256]
                diff = V-sq(V)
                assert np.all(diff % M == 0) and np.all(V.sum(axis=1) % M == 0)
                rhs = ((diff//M)&1) @ powers
                rhs |= (((-V.sum(axis=1)//M)&1) << n)
                codes = low[rhs & ((1<<split)-1)] ^ high[rhs >> split]
                ok = (codes >> n) == 0
                if np.any(ok):
                    H = (codes[ok,None] ^ kernel[None,:]).ravel()
                    Z = np.repeat(V[ok], len(kernel), axis=0) + M*((H[:,None] >> inds)&1)
                    children.append(Z)
            U = np.concatenate(children) if children else np.empty((0,n),dtype=np.int64)
            counts.append(len(U))
            if k == 1:
                assert len(U) == expected4
            if len(U) == 0:
                break
            for start in range(0,len(U),256):
                V = U[start:start+256]
                centered = np.where(V >= M, V-2*M, V)
                centered = centered[centered.sum(axis=1) == 0]
                for z in centered[np.all(centered == sq(centered),axis=1)]:
                    ans = tuple(map(int,z))
                    if ans not in hits:
                        hits.add(ans)
                        print("EXACT HIT", "K lexicographic =",K,"u =",ans,"sum =",sum(ans),
                              "square-minus-u =",tuple(map(int,sq(z[None,:])[0]-z)),flush=True)
            if len(U) > 32768:
                break
        print("n",n,"mask",hex(mask),"counts modulo 2^k from k=1:",counts,
              "last k",len(counts),"certified centered box radius",(1 << (len(counts)-1))-1,
              "exact hits",len(hits),flush=True)
```
