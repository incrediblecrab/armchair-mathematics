```python
import itertools as it
import math
from collections import Counter
from functools import lru_cache
import numpy as np

def pack(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

def avoiding(red, n, universe):
    # L and R use both interval endpoints, starting at its left or right endpoint.
    L = R = red
    for k in range(3, 15):
        U = [[0]*n for _ in range(n)]
        V = [[0]*n for _ in range(n)]
        for j in range(k-1, n):
            acc = 0
            for i in range(j-k+1, -1, -1):
                acc |= R[i+1][j]
                U[i][j] = red[i][j] & acc
        for i in range(n-k+1):
            acc = 0
            for j in range(i+k-1, n):
                acc |= L[i][j-1]
                V[i][j] = red[i][j] & acc
        L, R = U, V
    hit = 0
    for i in range(n-13):
        for j in range(i+13, n):
            hit |= L[i][j] | R[i][j]
    return universe ^ hit

@lru_cache(None)
def combinations(n,k):
    return tuple(it.combinations(range(n),k))

def mask(t):
    return sum(1 << x for x in t)

def insertion_table(s,k):
    n = 13+k
    old_masks = np.array([mask(t) for t in combinations(13,s)], dtype=np.int32)
    new_masks = np.array([mask(t) for t in combinations(n,k)], dtype=np.int32)
    new = ((new_masks[:,None] >> np.arange(n)) & 1).astype(bool)
    old_index = np.maximum(0,(~new).cumsum(axis=1)-1)
    shape = len(old_masks),len(new_masks)
    bits = math.prod(shape)
    universe = (1 << bits)-1
    X = [pack(np.broadcast_to(new[:,p],shape)) for p in range(n)]
    D = [pack((((old_masks[:,None] >> old_index[None,:,p]) & 1) != 0) &
              ~new[None,:,p]) for p in range(n)]
    red = [[0]*n for _ in range(n)]
    for i,j in combinations(n,2):
        red[i][j] = universe ^ ((X[i]&D[j]) | (D[i]&X[j]))
    good = avoiding(red,n,universe)
    arr = np.unpackbits(np.frombuffer(good.to_bytes((bits+7)//8,"little"),dtype=np.uint8),
                        bitorder="little",count=bits).reshape(shape)
    return old_masks.tolist(),arr

four,arr = insertion_table(4,4)
gap_vectors = [tuple(p-i for i,p in enumerate(t)) for t in combinations(17,4)]
ext = {d:[gap_vectors[j] for j in np.flatnonzero(row)] for d,row in zip(four,arr)}
assert sum(map(len,ext.values())) == 1354
def viable_five(k):
    f,a = insertion_table(5,k)
    return {m for m,row in zip(f,a) if row.any()}
vA,vC = viable_five(4),viable_five(3)
assert (len(vA),len(vC)) == (809,1244)

def one_mask(core,removed,gaps):
    pos = out = 0
    for i,x in enumerate(core):
        pos += gaps.count(i)
        if x != removed:
            if x == 1:
                out |= 1 << pos
            pos += 1
    return out

@lru_cache(None)
def shuffle(a,b):
    return tuple(bytes(3 if i in t else 7 for i in range(a+b))
                 for t in combinations(a+b,a))

def merges(core,g3,g7):
    blocks = []
    fixed = bytearray()
    for i in range(14):
        a,b = g3.count(i),g7.count(i)
        if a and b:
            blocks.append((bytes(fixed),))
            fixed.clear()
            blocks.append(shuffle(a,b))
        else:
            fixed.extend(b'\x03'*a+b'\x07'*b)
        if i<13:
            fixed.append(core[i])
    if not blocks:
        yield bytes(fixed)
    else:
        blocks.append((bytes(fixed),))
        for t in it.product(*blocks):
            yield b''.join(t)

all21 = live21 = pairs17 = 0
cores21 = set()
sample = None
buf,ids = [],[]
def flush():
    global all21,live21,sample
    if not buf:
        return
    n,m = 21,len(buf)
    w = np.frombuffer(b''.join(buf),dtype=np.uint8).reshape(m,n)
    universe = (1 << m)-1
    X = {x:[pack(w[:,i]==x) for i in range(n)] for x in (3,4,6,7)}
    # Within this projection the only blue label pairs are 34, 37, 67.
    red = [[0]*n for _ in range(n)]
    for i,j in combinations(n,2):
        blue = ((X[3][i] & (X[4][j]|X[7][j])) | (X[3][j] & (X[4][i]|X[7][i])) |
                (X[6][i] & X[7][j]) | (X[6][j] & X[7][i]))
        red[i][j] = universe ^ blue
    good = avoiding(red,n,universe)
    all21 += m
    live21 += good.bit_count()
    if good:
        if sample is None:
            sample = tuple(buf[(good & -good).bit_length()-1])
        selected = np.unpackbits(np.frombuffer(good.to_bytes((m+7)//8,"little"),dtype=np.uint8),
                                 bitorder="little",count=m).astype(bool)
        cores21.update(np.unique(np.asarray(ids)[selected]).tolist())
    buf.clear()
    ids.clear()

for d4 in four:
    if not ext[d4]:
        continue
    for d6 in four:
        if d4 & d6 or not ext[d6]:
            continue
        core = bytes(4 if d4>>i & 1 else 6 if d6>>i & 1 else 1 for i in range(13))
        choices3 = [g for g in ext[d4] if one_mask(core,4,g) in vC]
        choices7 = [g for g in ext[d6] if one_mask(core,6,g) in vA]
        for g3,g7 in it.product(choices3,choices7):
            pairs17 += 1
            for w in merges(core,g3,g7):
                buf.append(w)
                ids.append((d4<<13)|d6)
                if len(buf)==8192:
                    flush()
flush()
print("joint pairs of gap vectors",pairs17,"distinct 21-words",all21,
      "exactly avoiding at 21",live21,"distinct central B orders surviving",len(cores21),
      "first surviving projection",sample,flush=True)

# Whole-word pruning, independent of the projection enumeration. Charge
# each missing row/column deletion to its own vertex. Its slot cannot be
# filled unless that vertex has an original red neighbor on the proper side.
mult = (3,5,4,4,4,4,4,4)
isred = [[(i-j)%8 not in (1,4,7) for j in range(8)] for i in range(8)]
reddeg = [sum(m for m,r in zip(mult,row) if r)-1 for row in isred]
rm = [[y for y in range(8) if isred[x][y]] for x in range(8)]
# In right-first peeling, row slots at i number min(6,i+1,31-i);
# column slots number min(6,i,31-i). Reflection gives left-first slots.
slots = [(min(6,i+1,31-i),min(6,i,31-i),
          min(6,i,31-i),min(6,i,32-i)) for i in range(32)]
layer = {((0,)*8,0,0):1}
for i,(rr,rc,lr,lc) in enumerate(slots):
    out = {}
    for (p,e,f),count in layer.items():
        for x in range(8):
            if p[x] == mult[x]:
                continue
            left = sum(p[y] for y in rm[x])
            right = reddeg[x]-left
            u = e + max(0,rr-right) + max(0,rc-left)
            v = f + max(0,lr-right) + max(0,lc-left)
            if u<=1 and v<=1:
                key = (p[:x]+(p[x]+1,)+p[x+1:],u,v)
                out[key] = out.get(key,0)+count
    layer = out
print("whole 32-words passing the two necessary deletion-slot tests, by deficit pair",
      sorted((k[1:],v) for k,v in layer.items()),flush=True)
```
