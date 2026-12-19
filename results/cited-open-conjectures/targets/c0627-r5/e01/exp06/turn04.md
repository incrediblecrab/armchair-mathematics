```python
from itertools import permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np

start = time.monotonic()
q, n = 9, 29
V = np.array(list(product(range(2), repeat=3)), dtype=np.int16)
P = np.indices((q,)*3, dtype=np.int16).reshape(3,-1).T
def ix(x, m):
    return (x[...,0]*m+x[...,1])*m+x[...,2]

I = np.eye(3, dtype=np.int16)
sym, vp = [], []
for s in product((-1,1), repeat=3):
    for p in permutations(range(3)):
        g = I[list(p)]*np.array(s, dtype=np.int16)
        sym.append(g)
        W = V@g.T
        vp.append(ix(W-W.min(axis=0),2))
F = np.array([[1,1,0],[0,1,1],[1,0,1]],dtype=np.int16)

# Every capacity vector of total 29, modulo the affine symmetries of a cube.
# Coordinates of H are the capacities on vertices 1,...,7.
H = np.indices((9,)*7,dtype=np.int8).reshape(7,-1)
st = H.sum(0,dtype=np.int16)
caps, flat = [], []
for a in range(4,9):
    mask = (st==n-a) & (H.max(0)<=a) & (H[0]>=H[1]) & (H[1]>=H[3])
    pos = np.flatnonzero(mask)
    C = np.column_stack((np.full(len(pos),a,dtype=np.int8),H[:,pos].T))
    pw = (9**np.arange(7,-1,-1)).astype(np.int32)
    key = C@pw
    keep = np.ones(len(C),dtype=bool)
    for v in vp:
        keep &= (key>=C[:,v]@pw)
    caps.append(C[keep])
    flat.append(pos[keep])
C = np.concatenate(caps)
off = np.cumsum([0]+[len(c) for c in caps])
ordered = int(sum(np.count_nonzero(st==n-a) for a in range(9)))
print("q=9, total 29 per layer, labelled profiles",ordered,
      "symmetry representatives",len(C),flush=True)

# Seed each exact 18-term count vector with the bit for its payload.
# OR-prefixes along the seven capacity axes implement coordinatewise
# domination. At vertex zero the required count is 18-sum(other counts).
loc = np.flatnonzero((st<=18)&(st>=10))
z = 18-st[loc]
sums = ix((H[:,loc].T.astype(np.int16)@V[1:])%9,9)
del H, st
N = (q**3+63)//64
layers = np.zeros((len(C),N),dtype=np.uint64)
for b in range(N):
    part = sums//64==b
    inds, zs = loc[part], z[part]
    val = np.uint64(1) << (sums[part]%64).astype(np.uint64)
    for i,a in enumerate(range(4,9)):
        f = np.zeros((9,)*7,dtype=np.uint64)
        sel = zs<=a
        f.ravel()[inds[sel]] = val[sel]
        for ax in range(7):
            np.bitwise_or.accumulate(f,axis=ax,out=f)
        layers[off[i]:off[i+1],b] = f.ravel()[flat[i]]
del f
def bigint(row):
    return int.from_bytes(row.astype("<u8",copy=False).tobytes(),"little")
masks = list(map(bigint,layers))
print("canonical 2q cardinality min/max",min(v.bit_count() for v in masks),
      max(v.bit_count() for v in masks),"without zero",sum(not (v&1) for v in masks),
      "seconds",round(time.monotonic()-start,1),flush=True)

# Cluster nearby capacities by interleaving their bits. Each internal
# node stores the intersection of its leaves' exact 2q sumsets.
key = np.zeros(len(C),dtype=np.uint64)
for bit in range(3,-1,-1):
    for j in range(8):
        key = (key<<np.uint64(1)) | ((C[:,j]>>bit)&1).astype(np.uint64)
ordr = np.argsort(key,kind="stable")
size = 1<<(len(C)-1).bit_length()
tree = [0]*(2*size)
leaf = np.full(size,-1,dtype=np.int32)
for j,i in enumerate(ordr):
    tree[size+j] = masks[i]
    leaf[j] = i
# Duplicate the last leaf for padding; this changes no universal test.
for j in range(len(C),size):
    tree[size+j] = tree[size+len(C)-1]
    leaf[j] = leaf[len(C)-1]
for j in range(size-1,0,-1):
    tree[j] = tree[2*j] & tree[2*j+1]

def action(A):
    u = ix((P@A.T)%9,9)
    assert len(set(u))==729
    return np.argsort(u)
acts = [action(g) for g in sym]+[action(-F@g) for g in sym]

@lru_cache(maxsize=160000)
def mov(a,i):
    v = tree[i]
    if v==0: return 0
    t = np.unpackbits(np.frombuffer(v.to_bytes(92,"little"),dtype=np.uint8),
                      bitorder="little")
    return int.from_bytes(np.packbits(t[acts[a]],bitorder="little").tobytes(),"little")

def check(a,b):
    stack=[(1,1)]
    visits=0
    while stack:
        i,j=stack.pop()
        visits+=1
        if mov(a,i)&mov(48+b,j): continue
        if i>=size and j>=size:
            return visits,(C[leaf[i-size]].tolist(),C[leaf[j-size]].tolist(),
                           sym[a].tolist(),sym[b].tolist())
        if i.bit_length()<=j.bit_length() and i<size:
            stack.extend(((2*i,j),(2*i+1,j)))
        else:
            stack.extend(((i,2*j),(i,2*j+1)))
    return visits,None

rels = {}
for a,b in product(range(48),repeat=2):
    rels.setdefault(tuple((sym[a].T@(-F)@sym[b]).ravel()),(a,b))
visits=done=0
miss=[]
for a,b in rels.values():
    w,ex=check(a,b)
    visits+=w
    done+=1
    if ex is not None: miss.append(ex)
    if time.monotonic()-start>235:
        break
print("distinct relative orientations",len(rels),"completed",done,
      "orientations with a disjoint 2+2 pair",len(miss),
      "first such pair as canonical caps and two vertex actions",miss[:1],
      "tree comparisons",visits,"seconds",round(time.monotonic()-start,1),flush=True)
```
