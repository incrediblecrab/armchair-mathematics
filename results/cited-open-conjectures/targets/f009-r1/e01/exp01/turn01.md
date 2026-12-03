```python
from itertools import combinations, product, batched
from collections import Counter
import base64, zlib
import numpy as np

# Bit i is coordinate i; the first four indices encode (a,b) as 2*a+b.
X = np.array([[(w >> i) & 1 for i in range(6)] for w in range(64)], dtype=np.int16)
def act(w, g):
    return sum(((w >> (i ^ g)) & 1) << i for i in range(4)) | (
        (((w & 16) << 1) | ((w & 32) >> 1)) if g & 2 else w & 48)
O = sorted({tuple(sorted({act(w, g) for g in range(4)})) for w in range(64)})
oid = {w:j for j,o in enumerate(O) for w in o}
assert O[0] == (0,) and len(O) == 24
combos = [(0,) + c for k in (3,4,5) for c in combinations(range(1,len(O)),k)]

def rank2(v):
    u = next(((a,b) for a,b in v if a or b), None)
    return u is not None and any(u[0]*b != u[1]*a for a,b in v)
sig = []
for o in O:
    p,q,r,s,u,v = map(int,X[o[0]])
    sig.append(((p+q+r+s,u+v),(p+q-r-s,u-v),p-q+r-s,p-q-r+s))
def full(I):
    a,b,c,d = zip(*(sig[j] for j in I))
    return any(c) and any(d) and rank2(a) and rank2(b)

# Normalizing coordinate swaps and block complements give equivalent examples.
def swap(w,i,j):
    return w ^ (((1<<i)|(1<<j)) if ((w>>i)^(w>>j))&1 else 0)
maps = []
for c,h,k in product((0,15,48,63),range(2),range(2)):
    def transform(w):
        if h: w = swap(w,2,3)
        if k: w = swap(w,4,5)
        return w ^ c
    T = [oid[transform(o[0])] for o in O]
    assert all({transform(w) for w in o} == set(O[T[j]]) for j,o in enumerate(O))
    maps.append((oid[c],T))
def canonical(I):
    return min(tuple(sorted(T[j] for j in I)) for pre,T in maps if pre in I)

classes = Counter(canonical(I) for I in combos if full(I))
print("orbit representatives:", [o[0] for o in O])
print("full-dimensional labeled unions:", sum(classes.values()), "normalizer classes:",len(classes), flush=True)

# For H = V or an order-two subgroup, use cycle sums as coordinates on the
# averaged polytope. Every H-stable face is exposed by an H-invariant covector.
partitions = [
    ((0,1,2,3),(4,5)),
    ((0,1),(2,3),(4,),(5,)),
    ((0,2),(1,3),(4,5)),
    ((0,3),(1,2),(4,5)),
]
bits = np.uint64(1) << np.arange(64,dtype=np.uint64)
def directions(Z):
    # Every projected facet spans a hyperplane through r independent points.
    A = np.unique(Z,axis=0).astype(np.int32)
    r = A.shape[1]
    T = A[np.array(list(combinations(range(len(A)),r)))]
    D = T[:,1:] - T[:,:1]
    C = []
    for j in range(r):
        E = np.delete(D,j,axis=2)
        if r == 2:
            det = E[:,0,0]
        elif r == 3:
            det = E[:,0,0]*E[:,1,1]-E[:,1,0]*E[:,0,1]
        else:
            det = (E[:,0,:]*np.cross(E[:,1,:],E[:,2,:])).sum(axis=1)
        C.append((-1)**j * det)
    C = np.array(C).T
    C = C[np.any(C,axis=1)]
    C //= np.gcd.reduce(np.abs(C),axis=1)[:,None]
    return np.unique(np.concatenate([C,-C]),axis=0)

def prepare(part):
    Z = np.stack([X[:,cy].sum(axis=1) for cy in part],axis=1)
    fixed = np.uint64(sum(1<<w for w in range(64)
        if all(all(X[w,i] == X[w,cy[0]] for i in cy) for cy in part)))
    U = directions(Z)
    small = np.abs(U).max(axis=1) <= 1
    score = Z @ U.T
    vals, masks = [], []
    for o in O:
        s = score[list(o)]
        m = s.max(axis=0)
        vals.append(m)
        masks.append(np.bitwise_or.reduce(np.where(s==m,bits[list(o),None],np.uint64(0)),axis=0))
    V,B = np.array(vals),np.array(masks)
    return (V[:,small].copy(), B[:,small].copy(), fixed),(V,B,fixed)

def exposed(I, data):
    V,B,fix = data
    v = V[list(I)]
    return np.bitwise_or.reduce(np.where(v==v.max(axis=0),B[list(I)],np.uint64(0)),axis=0)

def bad_masks(faces,fix):
    q = faces[(faces & fix)==0]
    q = q & (q-np.uint64(1))
    return bool(np.any(q & (q-np.uint64(1))))

def pass_exact(I,data):
    f = exposed(I,data)
    if bad_masks(f,data[2]): return False
    fix = int(data[2])
    facets = []
    for q in sorted(set(map(int,f)),key=int.bit_count,reverse=True):
        if q.bit_count() >= 3 and not any(q & b == q for b in facets):
            facets.append(q)
    # Intersections of projected facets give every lifted H-stable face.
    # Three distinct cube vertices already imply dimension at least two.
    seen = set(facets)
    todo = list(facets)
    while todo:
        q = todo.pop()
        for b in facets:
            z = q & b
            if z.bit_count() >= 3 and z not in seen:
                if not z & fix: return False
                seen.add(z)
                todo.append(z)
    return True

data = [prepare(p) for p in partitions]
print("complete facet-direction counts:", [a[1][0].shape[1] for a in data],flush=True)
cheap = []
for batch in batched(classes,32):
    cheap.extend(I for I in batch if all(not bad_masks(exposed(I,s),s[2]) for s,_ in data))
print("after small-covector rejections:",len(cheap),"classes /",sum(classes[I] for I in cheap),"labeled",flush=True)
good = set()
for batch in batched(cheap,32):
    good.update(I for I in batch if all(pass_exact(I,a) for _,a in data))
print("exact face-valid counts (extra orbits, classes, labeled):",
      [(k,sum(len(I)==k+1 for I in good),sum(classes[I] for I in good if len(I)==k+1)) for k in (3,4,5)])
# Portable input for the character-count pass: bit j selects combos[j].
packed = np.packbits(np.array([I in good for I in combos],dtype=np.uint8),bitorder="little")
print("valid representative bitmap:", base64.b85encode(zlib.compress(packed.tobytes(),9)).decode())
```
