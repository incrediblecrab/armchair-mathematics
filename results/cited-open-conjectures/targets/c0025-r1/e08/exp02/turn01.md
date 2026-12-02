```python
import numpy as np
from collections import Counter
from fractions import Fraction as Q
from math import prod

# Columns are ordered e1,f1,e2,f2,e3,f3. J swaps adjacent coordinates.
P = [1, 0, 3, 2, 5, 4]
I = np.eye(6, dtype=np.uint8)
J = I[P]
mul = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]], dtype=np.uint8)
bar = np.array([0,1,3,2], dtype=np.uint8)
def mm(a, b):
    return np.bitwise_xor.reduce(mul[a[..., :, :, None], b[..., None, :, :]], axis=-2)

def bits(v):
    return [i for i in range(6) if (v >> i) & 1]
def jv(v):
    return ((v & 21) << 1) | ((v & 42) >> 1)
def vec(v):
    return np.array([(v >> i) & 1 for i in range(6)], dtype=np.uint8)
def transvection(v):
    assert np.bitwise_xor.reduce(mul[v, bar[v[P]]]) == 0
    return I ^ mul[v[:, None], bar[v[P]][None, :]]

vs = [1, 2, 4, 8, 16, 32, 5, 20]
orb = {1}
while True:
    new = orb | {x ^ v for x in orb for v in vs if (x & jv(v)).bit_count() % 2}
    if new == orb:
        break
    orb = new
assert len(orb) == 63  # hence the generators give every binary transvection

# Enumerate H by extending partial symplectic bases. Bit i+6*j is entry (i,j).
ones = sum(1 << (6*j) for j in range(6))
def pairing(A, b):
    t = np.zeros_like(A)
    for i in bits(b):
        t ^= A >> i
    return t & ones
H = np.array([0], dtype=np.uint64)
for j in range(6):
    target = (1 << (6*(j-1))) if j % 2 else 0
    H = np.concatenate([
        H[pairing(H, jv(v)) == target] | (v << (6*j)) for v in range(1,64)
    ])
H.sort()
assert len(H) == 1451520 and np.all(H[1:] > H[:-1])

def conjugate(A, v):
    b = jv(v)
    L = A ^ (pairing(A, b) * v)
    d = np.zeros_like(A)
    for i in bits(v):
        d ^= L >> (6*i)
    return L ^ ((d & 63) * sum(1 << (6*j) for j in bits(b)))

label = np.full(len(H), -1, dtype=np.int16)
reps, sizes = [], []
while True:
    unassigned = np.flatnonzero(label < 0)
    if not len(unassigned):
        break
    n = len(reps)
    f = unassigned[:1]
    reps.append(int(H[f[0]]))
    label[f] = n
    size = 1
    while len(f):
        A = H[f]
        nxt = []
        for v in vs:
            B = conjugate(A, v)
            ids = np.searchsorted(H, B)
            assert np.array_equal(H[ids], B)
            ids = ids[label[ids] < 0]
            label[ids] = n
            nxt.append(ids)
        f = np.concatenate(nxt)
        size += len(f)
    sizes.append(size)
assert sum(sizes) == len(H)

# Enumerate K\ S for K=Z(S)H by the projective alternating form [t^T J t].
# Equality of forms up to scalar is exactly equality of these right cosets:
# after rescaling, a unitary matrix preserving J bilinearly is binary.
gens = [transvection(vec(v)) for v in vs]
gens.append(transvection(np.array([1,0,2,0,0,0], dtype=np.uint8)))
Sorder = 2**15 * prod(2**i - (-1)**i for i in range(2,7))
Gorder = Sorder // 3
degree = Gorder // len(H)
assert degree == 6336
ii, jj = np.triu_indices(6, 1)
sh = (2*np.arange(15)).astype(np.uint32)
def keys(T):
    B = mm(T.swapaxes(1,2), T[:,P,:])[:,ii,jj]
    first = B[np.arange(len(B)), (B != 0).argmax(axis=1)]
    B = mul[bar[first, None], B]
    return np.sum(B.astype(np.uint32) << sh, axis=1, dtype=np.uint32)
f = I[None, :, :]
layers = [f]
seen = set(keys(f).tolist())
while len(f):
    nxt = []
    for r in gens:
        A = mm(f,r)
        take = []
        for i,k in enumerate(keys(A).tolist()):
            if k not in seen:
                seen.add(k)
                take.append(i)
        if take:
            nxt.append(A[take])
    if not nxt:
        break
    f = np.concatenate(nxt)
    layers.append(f)
T = np.concatenate(layers)
assert len(T) == degree
Ti = bar[T.swapaxes(1,2)][:,P,:][:,:,P]
assert np.all(mm(T,Ti) == I)

# For each h, conjugate by every coset representative t. Whenever t h t^-1
# is in K, identify its unique scalar and its actual binary H-class.
# This gives S-fusion, including splitting invisible to GL conjugacy.
shifts = (np.arange(6)[:,None] + 6*np.arange(6)[None,:]).astype(np.uint64)
hits, central, orders = [], [], []
incidence = Q(0)
for i,code in enumerate(reps):
    h = ((np.uint64(code) >> shifts) & 1).astype(np.uint8)
    p = h.copy()
    o = 1
    while not np.array_equal(p,I):
        p = mm(p,h)
        o += 1
    orders.append(o)
    Y = mm(mm(T,h),Ti)
    z = Y.max(axis=(1,2))
    keep = np.all((Y == 0) | (Y == z[:,None,None]), axis=(1,2))
    B = ((Y[keep] != 0).astype(np.uint64) << shifts).sum(axis=(1,2), dtype=np.uint64)
    ids = np.searchsorted(H,B)
    assert np.array_equal(H[ids],B)
    count = Counter(zip(label[ids].tolist(), (z[keep]-1).tolist()))
    hits.append(frozenset(count))
    # Number of cosets carrying h back into its own K-class, times |C_K(h)|.
    c = count[(i,0)] * 3 * (len(H)//sizes[i])
    assert Sorder % c == 0
    central.append(c)
    incidence += Q(sizes[i], len(H)*sum(count.values()))

def fusion(i,a):
    return frozenset((j,(b+a)%3) for j,b in hits[i])
covered = {}
mass = Q(0)
for a in range(3):
    added = []
    increment = Q(0)
    for i in range(len(reps)):
        key = fusion(i,a)
        assert all(fusion(j,b) == key and central[j] == central[i] for j,b in key)
        if key not in covered:
            covered[key] = (i,a)
            added.append(i)
            increment += Q(1,central[i])
    mass += increment
    print("scalar exponent", a, "new classes represented by H indices", added,
          "added fixed mass", increment)
assert mass == incidence
print("H index : packed representative, order, H-class size, SU centralizer, untwisted SU fusion (H index, scalar exponent)")
for i,code in enumerate(reps):
    print(i, ":", hex(code), orders[i], sizes[i], central[i], sorted(hits[i]))
delta = 1-mass
D = delta * Gorder
assert D.denominator == 1
residual = delta-Q(2,11)
print("degree, |PSU|, projective derangements:", degree, Gorder, D)
print("fixed SU classes, fixed mass, delta:", len(covered), mass, delta)
print("delta - 2/11:", residual, "threshold:", Q(329,3575),
      "excess:", residual-Q(329,3575), "counterexample:", delta < Q(89,325))
```
