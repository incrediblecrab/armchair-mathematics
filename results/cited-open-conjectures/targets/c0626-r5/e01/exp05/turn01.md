```python
from itertools import product
from functools import lru_cache
import numpy as np

q = 8
h = q // 2
P = 7*h
U = ((0,0), (1,0), (0,1), (1,1))

def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in compositions(n-i, k-1):
                yield (i,) + rest

# Start with the restricted test t_j = 2*d_j. There are always at
# least h+1 same-type double-bucket pairs; discard any excess.
Ms = [m for m in compositions(h+1, 3) if m[0] >= m[1] >= m[2]]
V = np.array(list(product(range(h*h), repeat=3)), dtype=np.int16)
FULL = (1 << len(V)) - 1
Ds = {m: list(product(*(range(a+1) for a in m))) for m in Ms}
Dall = set().union(*(set(ds) for ds in Ds.values()))
vmask = {}
for d in Dall:
    w = np.array(d, dtype=np.int16)
    x = (-(V % h) @ w) % h
    y = (-(V // h) @ w) % h
    r = x + h*y
    vmask[d] = tuple(int.from_bytes(np.packbits(r == i, bitorder='little').tobytes(),
                                     'little') for i in range(h*h))

@lru_cache(None)
def hit(d, residues):
    if residues == (1 << (h*h))-1:
        return FULL
    a = 0
    while residues:
        bit = residues & -residues
        a |= vmask[d][bit.bit_length()-1]
        residues -= bit
    return a

def layers(A):
    a,b,c,e = A
    R = [0]*(h+2)
    for i,j,z in product(range(b+1),range(c+1),range(e+1)):
        f = i+j+z
        bit = 1 << ((i+z)%h + h*((j+z)%h))
        lo = max(0, (P-f-a+1)//2)
        hi = min(h+1, (P-f)//2)
        for k in range(lo,hi+1):
            R[k] |= bit
    return R

tot = solo = 0
left = {m: 0 for m in Ms}
examples = []
for A in compositions(4*q-4, 4):
    tot += 1
    R = layers(A)
    if R[0] & 1:
        solo += 1
        continue
    for m in Ms:
        bad = FULL
        for d in Ds[m]:
            bad &= ~hit(d, R[sum(d)])
            if not bad:
                break
        left[m] += bad.bit_count()
        if bad and len(examples) < 12:
            idx = (bad & -bad).bit_length()-1
            v = tuple((int(i%h),int(i//h)) for i in V[idx])
            examples.append((A,m,v,bad.bit_count()))
print("q, A tuples, A feasible without doubles:", q,tot,solo)
print("For each sorted retained m, unresolved (A,v mod h) out of",tot*len(V),":",left)
print("Examples unresolved by the even-only restriction (not counterexamples):",examples)
```
