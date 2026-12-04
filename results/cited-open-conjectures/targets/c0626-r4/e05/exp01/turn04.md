```python
from collections import Counter
import numpy as np

# The only orbit surviving joint linearity at a=0,2 in turn 3.
cols = (1, 2, 4, 8, 23)
I = np.arange(32, dtype=np.uint8)
P = ((I[:, None] >> np.arange(5)) & 1).astype(np.int16)
W = 1 << np.arange(5)
pc = P.sum(axis=1)
xor = I[:, None] ^ I[None, :]
s = pc[:, None] + 2*pc[None, :]
r = s + 4*pc[31 ^ (I[:, None] | I[None, :])]
bp = P @ P[list(cols)]
q = ((bp % 2) @ W).astype(np.uint8)
carry = (((bp // 2 % 2) @ W)).astype(np.uint8)
high = carry[:, None, None] ^ I[None, :, None] ^ q[None, None, :]

def lengths(a, s, r):
    return (a + 4*s, 1 + (a-1)%4 + 4*r - 5)

def domain(a, b, low, high):
    X = lengths(a, s[:, None, :], r[:, None, :])
    Y = lengths(b, s[low[:, None, None], high], r[low[:, None, None], high])
    bad = np.zeros(high.shape, dtype=bool)
    for j in X:
        for k in Y:
            bad |= np.abs(j-k) == 1
    return ~bad.any(axis=2)

powers = np.left_shift(np.uint32(1), I.astype(np.uint32))
def shift_masks(g):
    # Entry (p,h) has bit b iff g[p,h XOR b].
    return (g[:, xor] * powers).sum(axis=2, dtype=np.uint32)

g0 = domain(0, 0, q, high)
g2 = domain(2, 2, q, high)
even = np.where(g0, shift_masks(g2), np.uint32(0))
odd = {}
for c0 in range(32):
    for u in (1, 3):
        odd[c0,u] = shift_masks(domain(
            1, u, q ^ c0, high ^ (q & c0)[:, None, None]))

stats = Counter()
by_c = Counter()
examples = []
signature = 0
def extend(V, cm):
    global signature
    n = V.shape[1]
    if n < 32:
        # Each row of V is a linear restriction on a subspace of size n.
        for start in range(0,len(V),256):
            old = V[start:start+256]
            right = old[:, None, :] ^ I[None, :, None]
            allowed = np.bitwise_and.reduce(even[np.arange(n,2*n),right], axis=2)
            allowed &= cm[start:start+256,None]
            i,h = np.nonzero(allowed)
            if len(i):
                extend(np.concatenate((old[i],right[i,h]),axis=1),allowed[i,h])
        return
    stats["distinct even-viable H"] += len(V)
    for c0 in range(32):
        rows = V[(cm & powers[c0]) != 0]
        if not len(rows):
            continue
        stats["even-viable (H,c0)"] += len(rows)
        for u in (1,3):
            cm1 = np.bitwise_and.reduce(odd[c0,u][I,rows],axis=1)
            for c1 in range(32):
                sel = np.flatnonzero(cm1 & powers[c1])
                if not len(sel):
                    continue
                count = len(sel)
                stats["(H,c0,u,c1) surviving all short coordinates"] += count
                by_c[c0,u] += count
                hs = rows[sel][:,[1,2,4,8,16]].astype(np.int64)
                codes = hs @ (32**np.arange(5,dtype=np.int64))
                codes += (c0 + 32*(c1 + 32*(u//2))) * 32**5
                signature ^= int(np.bitwise_xor.reduce(codes))
                if len(examples) < 40:
                    examples.extend((tuple(map(int,h)),c0,u,c1)
                                    for h in hs[:40-len(examples)])

extend(np.zeros((1,1),dtype=np.uint8), np.array([even[0,0]],dtype=np.uint32))
print("one orbit representative, without the orbit multiplier 20:", dict(stats))
print("survivors by (c0,u):", sorted(by_c.items()))
print("XOR of survivor codes:", signature)
print("first surviving (H columns,c0,u,c1):",examples)

# Independent check on printed representatives using actual coordinates at
# all 4096 inputs, including a=3 (redundant by complementation).
z = (P[:,None,:]+2*P[None,:,:]).reshape(-1,5)
def direct(a,z):
    return (a+4*z.sum(axis=1), 1+(a-1)%4+((4*z-1)%16).sum(axis=1))
for h,c0,u,c1 in examples:
    B = P[list(cols)]+2*P[list(h)]
    c = P[c0]+2*P[c1]
    for a in range(4):
        y = (z@B+a*c)%4
        assert not any(np.any(np.abs(j-k)==1) for j in direct(a,z)
                       for k in direct(u*a%4,y))
print("direct checks passed:",len(examples))
```
