```python
import numpy as np
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

F = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]], dtype=np.uint8)
I = np.eye(8, dtype=np.uint8)
one = I[6] ^ I[7]
G = 4**6 * (4**6 - 1) * (4**2 - 1)
shift = 2*np.arange(8, dtype=np.uint32)
weight = 1 << shift

def digits(x):
    return ((np.asarray(x, dtype=np.uint32)[...,None] >> shift) & 3).astype(np.uint8)

def pack(x):
    return (x.astype(np.uint32) @ weight).astype(np.uint16)

def mm(a, b):
    return np.bitwise_xor.reduce(F[a[..., :, :, None], b[..., None, :, :]], axis=-2)

def inv(a):
    b = np.concatenate((a, I), axis=1)
    for j in range(8):
        k = j + np.flatnonzero(b[j:,j])[0]
        b[[j,k]] = b[[k,j]]
        b[j] = F[[0,1,3,2][b[j,j]], b[j]]
        c = b[:,j].copy()
        c[j] = 0
        b ^= F[c[:,None], b[j]]
    assert np.array_equal(b[:,:8], I)
    return b[:,8:]

def dot(u, v):
    return np.bitwise_xor.reduce(F[u,v], axis=-1)

def cross(u, v):
    return F[np.roll(u,-1),np.roll(v,-2)] ^ F[np.roll(u,-2),np.roll(v,-1)]

# Zorn coordinates (u[3],v[3],a,b), with diagonal entries a,b.
def product(x, y):
    u,v,a,b = x[:3],x[3:6],x[6],x[7]
    w,z,c,d = y[:3],y[3:6],y[6],y[7]
    return np.r_[F[a,w]^F[d,u]^cross(v,z), F[c,v]^F[b,z]^cross(u,w),
                 F[a,c]^dot(u,z), F[b,d]^dot(v,w)]

X = digits(np.arange(4**8))
norm = F[X[:,6],X[:,7]] ^ dot(X[:,:3],X[:,3:6])
trace = X[:,6] ^ X[:,7]
R = np.zeros((4096,8), dtype=np.uint8)
kind = np.full(4096, -1, dtype=np.int8)
for i,n in enumerate((0,2)):  # 2 represents omega
    roots = (trace == 1) & (norm == n)
    idx = np.flatnonzero(roots & ((X[:,6] & 1) == 0))
    z = idx & 4095
    assert len(set(z)) == len(z) and np.all(kind[z] == -1)
    assert np.all(roots[pack(X[idx] ^ one)]) and roots.sum() == 2*len(z)
    R[z], kind[z] = X[idx], i
degrees = np.bincount(kind).tolist()
assert degrees == [2080,2016]

gens = []
cycle = I.copy()
cycle[:3,:3] = cycle[3:6,3:6] = np.roll(I[:3,:3], 1, axis=0)
gens.append(cycle)
for t in (1,2):
    a = I.copy()
    a[0,1] = a[4,3] = t
    gens.append(a)
gens.append(I[[3,4,5,0,1,2,7,6]])
a = I.copy()
a[0,[3,6,7]] = a[4,2] = a[5,1] = a[6,3] = a[7,3] = 1
gens.append(a)

basis_products = np.array([product(x,y) for x in I for y in I])
perms = []
for a in gens:
    assert np.array_equal(mm(a,basis_products.T).T,
                          [product(x,y) for x in a.T for y in a.T])
    image = mm(a,R.T).T
    p = (pack(image) & 4095).astype(int)
    assert np.all(kind[p] == kind)
    assert np.all(np.all(image == R[p], axis=1) | np.all(image == (R[p]^one), axis=1))
    perms.append(p)

# T[z] takes the base pair of its own orbit to z; U[z] is its inverse.
T = np.empty((4096,8,8), dtype=np.uint8)
U = np.empty_like(T)
seen = np.zeros(4096, dtype=bool)
ginv = [inv(a) for a in gens]
for i in range(2):
    base = np.flatnonzero(kind == i)[0]
    T[base] = U[base] = I
    seen[base] = True
    queue = deque([base])
    while queue:
        z = queue.popleft()
        for a,b,p in zip(gens,ginv,perms):
            y = p[z]
            if not seen[y]:
                seen[y] = True
                T[y],U[y] = mm(a,T[z]),mm(U[z],b)
                queue.append(y)
assert seen.all() and np.all(mm(U,T) == I)

def keys(rows):
    return np.ascontiguousarray(rows).view("V16").reshape(-1)

@lru_cache(None)
def right_table(raw):
    a = np.frombuffer(raw, dtype=np.uint8).reshape(8,8)
    return pack(mm(a.T,X.T).T)

scalar = np.array([pack(F[t,X]) for t in range(4)])

def lookup(sorted_keys, query):
    pos = np.searchsorted(sorted_keys, query)
    assert np.all(pos < len(sorted_keys)) and np.array_equal(sorted_keys[pos], query)
    return pos

def stabilizer_classes(i):
    z = np.flatnonzero(kind == i)
    S = np.concatenate([mm(U[p[z]],mm(a,T[z])) for a,p in zip(gens,perms)])
    rng = np.random.default_rng(20261203+i)
    gs = []
    for _ in range(3):
        a = I.copy()
        for j in rng.integers(len(S), size=9):
            a = mm(a,S[j])
        gs.append(a)
    target = G // len(z)
    known = {pack(I).tobytes()}
    while True:
        tables = [right_table(a.tobytes()) for a in gs]
        front = known.copy()
        while front:
            h = np.frombuffer(b"".join(front), dtype=np.uint16).reshape(-1,8)
            new = set()
            for tab in tables:
                new.update(keys(tab[h]).tolist())
            new.difference_update(known)
            known.update(new)
            assert len(known) <= target
            front = new
        if len(known) == target:
            break
        j = next(j for j,k in enumerate(keys(pack(S)).tolist()) if k not in known)
        gs.append(S[j])
    sk = np.sort(np.frombuffer(b"".join(known), dtype="V16"))
    H = sk.view(np.uint16).reshape(-1,8)
    edges = []
    for a in gs:
        left = np.zeros_like(H)
        for r,c in zip(*np.nonzero(a)):
            left[:,r] ^= scalar[a[r,c],H[:,c]]
        conj = right_table(inv(a).tobytes())[left]
        edges.append(lookup(sk, keys(conj)).astype(np.int32))
    cols = np.stack(edges,axis=1).ravel()
    graph = csr_matrix((np.ones(len(cols),dtype=np.int8),cols,
                        np.arange(target+1,dtype=np.int32)*len(gs)), shape=(target,target))
    k,lab = connected_components(graph,directed=False)
    _,first = np.unique(lab,return_index=True)
    print("degree, stabilizer size, stabilizer classes:", len(z),target,k,flush=True)
    return sk,lab,np.bincount(lab),digits(H[first])

data = [stabilizer_classes(i) for i in range(2)]
offset = [0,len(data[0][2])]
total = sum(len(d[2]) for d in data)
parent = list(range(total))
def root(x):
    while x != parent[x]:
        parent[x] = parent[parent[x]]
        x = parent[x]
    return x

# Two stabilizer classes fuse iff a transporter between fixed pairs
# conjugates a representative of one into the other.
records = []
for i,(_,_,sizes,reps) in enumerate(data):
    for j,h in enumerate(reps):
        node = offset[i]+j
        image = mm(h,R.T).T
        fixed = np.all(image == R,axis=1) | np.all(image == (R^one),axis=1)
        f = tuple(map(int,np.bincount(kind[fixed],minlength=2)))
        assert f[i] > 0
        for k in range(2):
            z = np.flatnonzero(fixed & (kind == k))
            if len(z):
                sk,lab,_,_ = data[k]
                conj = mm(U[z],mm(h,T[z]))
                ids = lab[lookup(sk,keys(pack(conj)))]
                for v in np.unique(ids):
                    parent[root(node)] = root(offset[k]+int(v))
        power = h.copy()
        order = 1
        while not np.array_equal(power,I):
            power = mm(power,h)
            order += 1
        records.append((node,i,int(sizes[j]),order,f))

classes = {}
for node,i,n,order,f in records:
    o,ff,hits = classes.setdefault(root(node),(order,f,[0,0]))
    assert (o,ff) == (order,f)
    hits[i] += n

hist = Counter()
mass = 0
means = [0,0]
D = [0,0]
for order,f,hits in classes.values():
    sizes = {Fraction(degrees[k]*hits[k],f[k]) for k in range(2) if f[k]}
    assert len(sizes) == 1
    s = sizes.pop()
    assert s.denominator == 1 and G % int(s) == 0
    s = int(s)
    hist[(order,G//s,*f)] += 1
    mass += s
    for k in range(2):
        means[k] += s*f[k]
        if f[k] == 0:
            D[k] += s
assert mass <= G and means == [G,G]
print("(order, centralizer, fixed split, fixed nonsplit): multiplicity")
for row,num in sorted(hist.items()):
    print(row,num)
print("ambient mass missing both stabilizers:", G-mass)
for k in range(2):
    D[k] += G-mass
    print("degree, mean fixed, D, delta, 325D-89|G|:",
          degrees[k], Fraction(means[k],G), D[k], Fraction(D[k],G), 325*D[k]-89*G)
```
