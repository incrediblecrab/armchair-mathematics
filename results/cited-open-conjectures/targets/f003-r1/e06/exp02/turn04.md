```python
import itertools
import math
import random
from collections import Counter

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

# Offline construction for the missing target J3. Start with its maximal
# L2(19) in the 9-dimensional projective unitary representation. A Sylow
# 5 also lies in (3 x A6):2, so look for a projective 3 centralizing it.
target = 50232960
rng = random.Random(622)
F = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]], np.uint8)
sq = np.array([0,1,3,2], np.uint8)
I = np.eye(9, dtype=np.uint8)

def mm(a,b):
    return np.bitwise_xor.reduce(F[a[..., :, :, None], b[..., None, :, :]], axis=-2)

def mp(a,k):
    r = np.eye(len(a), dtype=np.uint8)
    while k:
        if k & 1: r = mm(r,a)
        a = mm(a,a)
        k //= 2
    return r

def rref(a):
    a = a.copy()
    row, piv = 0, []
    for j in range(a.shape[1]):
        p = next((p for p in range(row,len(a)) if a[p,j]), None)
        if p is None: continue
        a[[row,p]] = a[[p,row]]
        a[row] = F[sq[a[row,j]], a[row]]
        col = a[:,j].copy()
        col[row] = 0
        a ^= F[col[:,None],a[row]]
        piv.append(j)
        row += 1
        if row == len(a): break
    return a,piv

def mi(a):
    n = len(a)
    r,p = rref(np.column_stack((a,np.eye(n,dtype=np.uint8))))
    assert p == list(range(n))
    return r[:,n:]

def kernel(a):
    r,p = rref(a)
    free = [j for j in range(a.shape[1]) if j not in p]
    v = np.zeros((a.shape[1],len(free)),np.uint8)
    v[free,:] = np.eye(len(free),dtype=np.uint8)
    v[p,:] = r[:len(p),free]
    return v

def normalize(a):
    col = a[..., :, 0]
    idx = np.argmax(col != 0, axis=-1)[...,None]
    sc = np.take_along_axis(col,idx,axis=-1)[...,None]
    assert np.all(sc)
    return F[sq[sc],a]

def order(a,limit=60):
    b = I
    for j in range(1,limit+1):
        b = mm(b,a)
        if b[0,0] and np.array_equal(b,F[b[0,0],I]): return j
    return 0

def rows(a):
    return "/".join("".join(map(str,r)) for r in a.tolist())

# F_(2^18) = F2[z]/Phi_19(z); Hermitian form Tr(x^512 y) over F4.
def mul(x,y):
    r = 0
    while y:
        if y&1: r ^= x
        y >>= 1
        x <<= 1
        if x>>18: x ^= (1<<19)-1
    return r

def pw(x,k):
    r = 1
    while k:
        if k&1: r = mul(r,x)
        x = mul(x,x)
        k >>= 1
    return r

z = [pw(2,j) for j in range(19)]
omega = 0
for k in sorted({i*i%19 for i in range(1,19)}): omega ^= z[k]
assert mul(omega,omega)==omega^1
f4 = [0,1,omega,omega^1]
basis = z[:9]
elts = np.array([0],np.int32)
for b in basis: elts = np.concatenate([elts^mul(a,b) for a in f4])
assert len(np.unique(elts)) == 4**9
logs = np.empty(4**9,np.int32)
logs[elts] = np.arange(4**9)
def coords(x):
    return [(int(logs[x])>>(2*j))&3 for j in range(9)]
def mat(fn):
    return np.array([coords(fn(x)) for x in basis],np.uint8).T.copy()
def tr(x):
    r = 0
    for _ in range(9):
        r ^= x
        x = pw(x,4)
    return f4.index(r)
def fourier(x):
    r = 0
    for j in range(9):
        e = (2<<j)%19
        r ^= mul(z[e]^z[-e],x)
        x = pw(x,4)
    return r

U,W = mat(lambda x:mul(2,x)),mat(fourier)
barM = mat(lambda x:pw(x,512))  # apply entrywise F4 squaring BEFORE barM
H = np.array([[tr(mul(pw(x,512),y)) for y in basis] for x in basis],np.uint8)
def unitary(g):
    return np.array_equal(mm(mm(sq[g].T,H),g),H)
assert unitary(U) and unitary(W)
assert [order(g) for g in (U,W,mm(U,W))]==[19,2,3]
assert np.array_equal(mm(barM,sq[barM]),I)
# Independent order certificate for the seed group (small enough to close).
def closure(gens,cap):
    stack = [I]
    seen = {I.tobytes()}
    while stack:
        batch = np.array(stack[-512:])
        del stack[-len(batch):]
        for g in gens:
            for a in normalize(mm(g,batch)):
                key = a.tobytes()
                if key not in seen:
                    seen.add(key)
                    stack.append(a.copy())
            if len(seen)>cap: raise RuntimeError(("subgroup exceeds bound",cap))
    return seen

assert len(closure([U,W],3420))==3420
uk = [mp(U,k) for k in range(19)]
for j in range(1,19):
    c = mm(W,uk[j])
    if order(c)==5: break
else: raise RuntimeError("no torus generator")
c = mp(c,6)
assert np.array_equal(mp(c,5),I)
P0 = kernel(c^I)
c2 = mm(c,c)
X,Y = [kernel(c2^F[t,c]^I) for t in (2,3)]
assert (P0.shape[1],X.shape[1],Y.shape[1])==(1,4,4)
def spanline(v):
    return np.column_stack((v,mm(c,v[:,None])[:,0]))
u = X[:,0]
for v in X.T:
    if len(rref(np.column_stack((spanline(u),spanline(v))))[1])==4: break
else: raise RuntimeError("F16 basis")
v1 = spanline(v)[:,1]
lines = [spanline(u^F[a,v]^F[b,v1]) for a,b in itertools.product(range(4),repeat=2)]
lines.append(spanline(v))
print("WEIL_SEED order=3420 torus_word=W*U^",j,
      "centralizer_lines",len(lines),flush=True)

probes = []
walk = I
for _ in range(45):
    walk = mm(mm(walk,uk[rng.randrange(1,19)]),W)
    probes.append(walk)
survivors = []
tested = 0
for i,j in itertools.combinations(range(17),2):
    B = np.column_stack((lines[i],lines[j]))
    D = mm(mm(sq[B].T,H),Y)
    dual = mm(Y,mi(D))
    P = np.column_stack((P0,B,dual))
    Pinv = mi(P)
    for l,m in itertools.product((1,2,3),repeat=2):
        if l==m and ((i,j)!=(0,1) or l==1): continue
        diag = np.array([1,l,l,m,m,l,l,m,m],np.uint8)
        g = mm(F[P,diag[None,:]],Pinv)
        assert np.array_equal(mm(c,g),mm(g,c)) and unitary(g)
        assert np.array_equal(mp(g,3),I)
        tested += 1
        for a in probes:
            o = order(mm(a,g))
            if not o or target%o: break
        else:
            h = g
            for _ in range(100):
                h = mm(mm(h,rng.choice(probes)),g)
                o = order(h)
                if not o or target%o: break
            else:
                survivors.append(g)
                print("OVERGROUP_CANDIDATE",i,j,l,m,rows(g),flush=True)
print("CENTRALIZING_THREES",tested,"passing_word_filter",len(survivors),flush=True)
print("U",rows(U),"W",rows(W),"SEMILINEAR_BAR",rows(barM),flush=True)
assert tested==818 and survivors

# Exact projective group order: orbit transversal + complete Schreier
# generators + closure of the stabilizer. No order inference from sampling.
shift = 2*np.arange(9,dtype=np.int32)
def project(v):
    lead = v[np.arange(len(v)),np.argmax(v!=0,axis=1)]
    assert np.all(lead)
    return np.sum(F[sq[lead,None],v].astype(np.int32)<<shift,axis=1)
nums = np.arange(1,4**9,dtype=np.int32)
vecs = ((nums[:,None]>>shift)&3).astype(np.uint8)
pts = nums[project(vecs)==nums]
V = ((pts[:,None]>>shift)&3).astype(np.uint8)
assert len(V)==87381
def perm(g):
    return np.searchsorted(pts,project(mm(g,V.T).T)).astype(np.int32)
def batches(a,step=384):
    for j in range(0,len(a),step): yield a[j:j+step]
def certify(gs,expected):
    ps = [perm(g) for g in gs]
    J = np.arange(len(V),dtype=np.int32)
    adj = coo_matrix((np.ones(len(gs)*len(V),np.int8),
                      (np.tile(J,len(gs)),np.concatenate(ps))),shape=(len(V),len(V)))
    _,lab = connected_components(adj,directed=False)
    sizes = Counter(lab.tolist())
    print("PROJECTIVE_ORBITS",sorted(sizes.values()),flush=True)
    label = min(sizes,key=lambda x:abs(sizes[x]-10000))
    orbit = J[lab==label]
    d = len(orbit)
    if expected%d: return False
    local = np.full(len(V),-1,np.int32)
    local[orbit] = np.arange(d)
    ps = [local[p[orbit]] for p in ps]
    invgs = [mi(g) for g in gs]
    trans = np.empty((d,9,9),np.uint8)
    tin = np.empty_like(trans)
    trans[0] = tin[0] = I
    visited = np.zeros(d,bool)
    visited[0] = True
    front = np.array([0],np.int32)
    while len(front):
        more = []
        for g,ig,p in zip(gs,invgs,ps):
            src = front[~visited[p[front]]]
            visited[p[src]] = True
            for s in batches(src):
                trans[p[s]] = mm(g,trans[s])
                tin[p[s]] = mm(tin[s],ig)
            more.append(p[src])
        front = np.concatenate(more)
    assert np.all(visited)
    schreier = {}
    for g,p in zip(gs,ps):
        for s in batches(np.arange(d)):
            for h in normalize(mm(tin[p[s]],mm(g,trans[s]))):
                schreier.setdefault(h.tobytes(),h.copy())
    orderH = expected//d
    sub = {I.tobytes()}
    hgens = []
    for key,h in schreier.items():
        if key in sub: continue
        hgens.append(h)
        sub = closure(hgens,orderH)
    assert set(schreier)<=sub
    print("SCHREIER_CERT orbit",d,"distinct_schreier",len(schreier),
          "stabilizer",len(sub),"projective_order",d*len(sub),flush=True)
    return d*len(sub)==expected

for g in survivors:
    if certify([U,W,g],target):
        print("CERTIFIED_J3_GENERATORS U W Z",rows(g),flush=True)
        for tag,a in (("U",U),("W",W),("Z",g)):
            h = normalize(mm(mm(barM,sq[a]),mi(barM)))
            same = [k for k in range(1,order(a)+1)
                    if np.array_equal(h,normalize(mp(a,k)))]
            print("BAR_ON",tag,"power_matches",same,"image",rows(h),flush=True)
        break
else:
    raise RuntimeError("no target-order overgroup certified")
```
