```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

# Rebuild ^3D4(2), where both parabolics and G2(2) have explicit embeddings.
# A vector in F8^8 is packed as three 8-bit planes, using t^3=t+1.
S = 211341312
target = Fraction(89,325)
I = (1 << np.arange(8,dtype=np.uint32))
byte = np.arange(256,dtype=np.uint32)
rng = np.random.default_rng(22410)

def twice(v):
    c = v >> 16
    return ((v << 8) & 0xffffff) ^ c ^ (c << 8)

def scale(v,a):
    return ((v if a&1 else 0) ^ (twice(v) if a&2 else 0)
            ^ (twice(twice(v)) if a&4 else 0))

def lut(X):
    b = np.zeros(256,dtype=np.uint32)
    for i,c in enumerate(X):
        k = 1 << i
        b[k:2*k] = b[:k] ^ c
    return b,twice(b),twice(twice(b))

def act(L,V):
    return L[0][V&255] ^ L[1][(V>>8)&255] ^ L[2][V>>16]

def mm(X,Y):
    return act(lut(X),Y)

def batch_product(X,Y):
    # X is a batch; Y is either one matrix or a corresponding batch.
    out = np.zeros_like(X)
    for j in range(8):
        col = X[:,j,None]
        for s in (0,8,16):
            out ^= col & (np.uint32(0)-((Y>>(j+s))&1))
            col = twice(col)
    return out

def inverse(X):
    # The bilinear Gram matrix switches i and i+4.
    X = np.atleast_2d(X)
    V = np.zeros_like(X)
    for i in range(8):
        for j in range(8):
            for s in (0,8,16):
                V[:,j] |= ((X[:,i^4]>>((j^4)+s))&1) << (i+s)
    return V

def root(i,j,a,neg):
    if neg:
        i,j = j,i
    X = I.copy()
    X[j] ^= scale(I[i],a)
    X[i^4] ^= scale(I[j^4],a)
    return X

def sq(a):
    x = int(scale(np.uint32(a&1 | ((a>>1&1)<<8) | ((a>>2&1)<<16)),a))
    return (x&1) | ((x>>7)&2) | ((x>>14)&4)

def outer(a,neg=False):
    b = sq(a)
    return mm(root(0,1,a,neg),mm(root(2,3,b,neg),root(2,7,sq(b),neg)))

def middle(neg=False):
    return root(1,2,1,neg)

pos = [middle()]+[outer(a) for a in (1,2,4)]
neg = [middle(True)]+[outer(a,True) for a in (1,2,4)]
allgens = pos+neg
assert all(np.array_equal(mm(x,x),I) for x in allgens)
def w(a,ai):
    return mm(outer(a),mm(outer(ai,True),outer(a)))
tor = mm(w(2,5),w(1,1))
assert np.array_equal(np.bitwise_or.reduce(tor.reshape(1,8),axis=0)&255,
                      tor&255)
assert all((int(v)|(int(v)>>8)|(int(v)>>16))&255 == int(I[j])
           for j,v in enumerate(tor))

def vector_orbit(seed,generators,size):
    tabs = [lut(x) for x in generators]
    dom = [seed]
    seen = {seed}
    T = np.empty((size,8),dtype=np.uint32)
    T[0] = I
    for i,v in enumerate(dom):
        for a,b,c in tabs:
            j = int(a[v&255]^b[v>>8&255]^c[v>>16])
            if j not in seen:
                assert len(dom)<size
                seen.add(j)
                T[len(dom)] = act((a,b,c),T[i])
                dom.append(j)
    assert len(dom)==size
    return np.array(dom,dtype=np.uint32),T

# The nonsingular vector e4+e_-4 is fixed by the binary G2 subgroup.
U,T = vector_orbit(8+128,allgens,17472)
Ti = inverse(T)
assert np.all(batch_product(Ti,T)==I)

def key(A):
    return np.ascontiguousarray(A).reshape(-1,8).view("V32").ravel()

def closure(gs,size):
    seen = {I.tobytes()}
    front = I[None]
    layers = [front]
    tabs = [lut(g) for g in gs]
    while len(front):
        new = []
        for L in tabs:
            ys = act(L,front)
            keep = []
            for j,y in enumerate(ys):
                k = y.tobytes()
                if k not in seen:
                    seen.add(k)
                    keep.append(j)
            if keep:
                new.append(ys[keep])
        assert len(seen)<=size
        if not new:
            break
        front = np.concatenate(new)
        layers.append(front)
    assert len(seen)==size,(len(seen),size)
    A = np.concatenate(layers)
    return A[np.argsort(key(A))]

def subgroup(gs,size):
    A = closure(gs,size)
    keys = key(A)
    edges = np.empty((size,len(gs)),dtype=np.int32)
    for j,g in enumerate(gs):
        C = batch_product(act(lut(g),A),inverse(g)[0])
        z = key(C)
        idx = np.searchsorted(keys,z)
        assert np.all(keys[idx]==z)
        edges[:,j] = idx
    graph = csr_matrix((np.ones(edges.size,dtype=np.uint8),edges.ravel(),
                        np.arange(0,edges.size+1,len(gs),dtype=np.int32)),
                       shape=(size,size))
    _, cls = connected_components(graph,directed=False)
    _, reps, sizes = np.unique(cls,return_counts=True,return_index=True)
    assert sum(map(int,sizes))==size
    return A,[(A[i],size//int(k)) for i,k in zip(reps,sizes)]

H,hr = subgroup([pos[0],pos[1],neg[0],neg[1]],12096)
assert np.all(H<256) and np.all((H[:,3]^H[:,7])==136)
assert len(H)*len(T)==S
Hi = inverse(H)
print("^3D4(2) order certified by orbit-stabilizer:",len(T),len(H),S,flush=True)

# The two parabolic domains: projective orbit of e1, and translates of
# the projective line <e1,e2>. Its nine points are a generalized-hexagon line.
pts0,_ = vector_orbit(1,allgens,7*2457)
del _
lookup = np.full(1<<24,65535,dtype=np.uint16)
pts = []
for v0 in pts0:
    v = int(v0)
    if lookup[v]==65535:
        for a in range(1,8):
            lookup[scale(v,a)] = len(pts)
        pts.append(v)
pts = np.array(pts,dtype=np.uint32)
assert len(pts)==2457
first = tuple(sorted([int(lookup[2])]+[int(lookup[1^scale(2,a)]) for a in range(8)]))
gacts = [lookup[act(lut(x),pts)] for x in allgens]
lines,used = [first],{first}
for line in lines:
    for g in gacts:
        z = tuple(sorted(int(g[i]) for i in line))
        if z not in used:
            used.add(z)
            lines.append(z)
    assert len(lines)<=819
lines = np.array(lines,dtype=np.uint16)
assert len(lines)==819

data = [("G2(2)",17472,hr)]
for label,degree,extra in [("P (9 points per line)",819,neg[1:]),
                           ("P (3 lines per point)",2457,neg[:1])]:
    P,rows = subgroup(pos+extra+[tor],S//degree)
    if degree==2457:
        assert np.all(lookup[P[:,0]]==lookup[1])
    else:
        assert np.all(((P[:,0]|P[:,1]) & np.uint32(0xfcfcfc))==0)
    data.append((label,degree,rows))
    print("Constructed",label,"index",degree,"H-classes",len(rows),flush=True)
    del P

amb = []
buckets = defaultdict(list)
covered = 0
def fuse(x):
    global covered
    L = lut(x)
    y,m = x,1
    while not np.array_equal(y,I):
        y,m = act(L,y),m+1
        assert m<=100
    perm = lookup[act(L,pts)]
    counts = (int(np.count_nonzero(act(L,U)==U)),
              int(np.count_nonzero(np.all(np.sort(perm[lines],axis=1)==lines,axis=1))),
              int(np.count_nonzero(perm==np.arange(len(pts)))))
    sig = (m,counts)
    # h^-1 x h arrays versus t^-1 y t arrays test actual G-conjugacy,
    # including when all three permutation characters agree.
    tk = key(batch_product(Ti,act(L,T)))
    def membership(k):
        j = np.searchsorted(k,tk)
        return (j<len(k)) & (k[np.minimum(j,len(k)-1)]==tk)
    for j in buckets[sig]:
        if np.any(membership(amb[j][3])):
            return j
    hk = key(batch_product(Hi,act(L,H)))
    k,ns = np.unique(hk,return_counts=True)
    assert np.all(ns==ns[0])
    c = int(ns[0])*int(np.count_nonzero(membership(k)))
    assert c and c%m==0 and S%c==0
    j = len(amb)
    amb.append((m,c,counts,k))
    buckets[sig].append(j)
    covered += S//c
    assert covered<=S
    return j

hdata = []
for label,degree,rs in data:
    rows,image = [],set()
    for x,ch in rs:
        j = fuse(x)
        m,c,_,_ = amb[j]
        assert c%ch==0
        rows.append((m,ch))
        image.add(j)
    hdata.append((rows,image))
    print("Fused",label,"image size",len(image),"ambient mass",covered,flush=True)

for trial in range(600):
    if covered==S:
        break
    fuse(mm(T[rng.integers(len(T))],H[rng.integers(len(H))]))
print("Ambient classes",len(amb),"covered",covered,"of",S,"draws",trial,flush=True)
assert covered==S

def bound(rows):
    adj = [[j for j,(mh,ch) in enumerate(rows) if mh==m and c%ch==0]
           for m,c,_,_ in amb]
    owner = {}
    def augment(i,seen):
        for j in adj[i]:
            if j not in seen:
                seen.add(j)
                if j not in owner or augment(owner[j],seen):
                    owner[j] = i
                    return True
        return False
    return sum((Fraction(1,amb[i][1]) for i in sorted(range(len(amb)),key=lambda i:amb[i][1])
                if not augment(i,set())),Fraction())

print("Ambient (order,centralizer,multiplicity):",
      sorted((*k,v) for k,v in Counter((m,c) for m,c,_,_ in amb).items()))
for i,((label,degree,_),(rows,image)) in enumerate(zip(data,hdata)):
    missing = Counter()
    assert sum(f[i]*(S//c) for m,c,f,k in amb)==S
    for j,(m,c,f,k) in enumerate(amb):
        assert bool(f[i])==(j in image)
        if not f[i]:
            missing[m,c] += 1
    exact = sum((Fraction(n,c) for (m,c),n in missing.items()),Fraction())
    lo = bound(rows)
    assert lo<=exact
    print(label,"degree",degree,"matching",lo,"exact",exact,
          "D",exact*S,"gap",exact-target,
          "missing (order,centralizer,multiplicity)",sorted((*k,v) for k,v in missing.items()))
```
