```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

# Test the sporadic maximal stabilizer J2 < G2(4), not a sporadic ambient
# group. Construct the embedding; do not assume an abstract J2 fusion.
S, Jsize = 251596800, 604800
target = Fraction(89,325)
rng = np.random.default_rng(22411)
I = (1 << np.arange(6,dtype=np.uint16))
V = np.arange(4096,dtype=np.uint16)

# F4 = F2[t]/(t^2+t+1); each vector is two contiguous six-bit planes.
def t(v):
    h = v >> 6
    return h ^ (((v & 63) ^ h) << 6)
def sc(v,a):
    return (v if a&1 else 0) ^ (t(v) if a&2 else 0)
def lut(X):
    b = np.zeros(64,dtype=np.uint16)
    for i,c in enumerate(X):
        k = 1 << i
        b[k:2*k] = b[:k] ^ c
    return (b[None,:] ^ t(b)[:,None]).ravel()
def mm(X,Y):
    return lut(X)[Y]
def bm(X,Y):
    out = np.zeros_like(X)
    for i in range(6):
        u = X[:,i,None]
        out ^= u & (-((Y>>i)&1))
        out ^= t(u) & (-((Y>>(6+i))&1))
    return out
def inv(X):
    X = np.atleast_2d(X)
    out = np.zeros_like(X)
    for i in range(6):
        for j in range(6):
            w = X[:,(i+3)%6]
            k = (j+3)%6
            out[:,j] |= (((w>>k)&1)<<i) ^ (((w>>(6+k))&1)<<(6+i))
    return out

# Triality-fixed simple root groups of D4 on the six-dimensional
# symplectic quotient (e4+f4)^perp / <e4+f4>.
def root(short,a,neg):
    i,j = (0,1) if short else (1,2)
    if neg:
        i,j = j,i
    X = I.copy()
    X[j] ^= sc(I[i],a)
    X[i+3] ^= sc(I[j+3],a)
    if short:
        k,h = (2,5) if neg else (5,2)
        X[k] ^= sc(I[h],(0,1,3,2)[a])
    return X

gg = [root(s,a,b) for a in (1,2) for s in (False,True) for b in (False,True)]
binary = gg[:4]
tau = binary[2]
kg = []
for i in (0,1):
    for j,g in enumerate(binary):
        a = mm(g,tau) if i else g
        if i ^ (j>=2):
            a = mm(tau,a)
        if not np.array_equal(a,I) and not any(np.array_equal(a,h) for h in kg):
            kg.append(a)
# K = G2(2)' contains the long-root L3(2). Its centralizing scalar
# on the two dual three-spaces produces a second copy of K.
D = np.array([sc(v,2 if j in (0,4,5) else 3) for j,v in enumerate(I)],
             dtype=np.uint16)
Di = inv(D)[0]
jg = kg + [mm(D,mm(x,Di)) for x in kg]

def keys(a):
    return np.ascontiguousarray(a).reshape(-1,6).view("V12").ravel()

def small_group(gs,cap):
    tabs = [lut(x) for x in gs]
    seen,front,layers = {I.tobytes()},I[None],[I[None]]
    while len(front):
        more = []
        for L in tabs:
            batch = L[front]
            keep = []
            for j,row in enumerate(batch):
                b = row.tobytes()
                if b not in seen:
                    seen.add(b)
                    keep.append(j)
            if keep:
                more.append(batch[keep])
        assert len(seen)<=cap
        if not more:
            break
        front = np.concatenate(more)
        layers.append(front)
    A = np.concatenate(layers)
    A = A[np.argsort(keys(A))]
    n = len(A)
    ak = keys(A)
    edges = np.empty((n,len(gs)),dtype=np.int32)
    for j,(g,L) in enumerate(zip(gs,tabs)):
        z = keys(bm(L[A],inv(g)[0]))
        idx = np.searchsorted(ak,z)
        assert np.all(ak[idx]==z)
        edges[:,j] = idx
    graph = csr_matrix((np.ones(edges.size,np.uint8),edges.ravel(),
                        np.arange(0,edges.size+1,len(gs),dtype=np.int32)),shape=(n,n))
    _,cl = connected_components(graph,directed=False)
    return A,A[np.unique(cl,return_index=True)[1]]

K,kr = small_group(kg,6048)
B,br = small_group(binary,12096)
assert (len(K),len(B)) == (6048,12096)

canon = np.minimum(V,np.minimum(t(V),t(t(V))))
projs = V[(canon==V)&(V!=0)]
pid = np.searchsorted(projs,canon)
assert len(projs)==1365
def perm(x):
    return pid[lut(x)[projs]].astype(np.uint16)

def obj_orbit(seed,gs,cap):
    seed = np.sort(np.array(seed,dtype=np.uint16))
    dom,seen = [seed],{seed.tobytes()}
    T = np.empty((cap,6),dtype=np.uint16)
    T[0] = I
    actions = [(perm(g),lut(g)) for g in gs]
    for i,obj in enumerate(dom):
        for act,L in actions:
            y = np.sort(act[obj])
            k = y.tobytes()
            if k not in seen:
                assert len(dom)<cap, ("orbit exceeds",cap)
                seen.add(k)
                T[len(dom)] = L[T[i]]
                dom.append(y)
    return np.stack(dom),T[:len(dom)]

# Two independent order bounds certify J, not merely its containment:
# the J-orbit of the binary geometry has 100 members, while G permutes
# 416 translates of a J-invariant proper subset of the 1365 points.
F = np.stack([perm(x) for x in jg],axis=1)
graph = csr_matrix((np.ones(F.size,np.uint8),F.ravel(),
                    np.arange(0,F.size+1,len(jg),dtype=np.int32)),shape=(1365,1365))
_,cl = connected_components(graph,directed=False)
orbits = [np.flatnonzero(cl==z) for z in np.unique(cl)]
print("Candidate J2 projective subdegrees:",sorted(map(len,orbits)),flush=True)
simplex = pid[1:64]
assert len(set(simplex))==63
jo,Tj = obj_orbit(simplex,jg,100)
jdom,_ = obj_orbit(min(orbits,key=len),gg,416)
assert len(jo)*len(K)==Jsize and len(jdom)*Jsize==S
print("J2 order certified:",len(jo),len(K),"index",len(jdom),flush=True)
_,Tg = obj_orbit(simplex,gg,20800)
assert len(Tg)*len(B)==S
del _
print("Ambient transversal:",len(Tg),"times",len(B),flush=True)

# For L = T H, compare t^-1 x t with h^-1 y h. Their coincidences
# count the L-conjugators exactly; never identify classes by element order.
class Census:
    def __init__(self,T,H,size):
        self.T,self.Ti,self.H,self.Hi,self.size = T,inv(T),H,inv(H),size
        self.rows,self.buckets,self.covered = [],defaultdict(list),0
    def add(self,x):
        L = lut(x)
        y,m = x,1
        while not np.array_equal(y,I):
            y,m = L[y],m+1
            assert m<=100
        tk = keys(bm(self.Ti,L[self.T]))
        def hits(k):
            j = np.searchsorted(k,tk)
            return (j<len(k)) & (k[np.minimum(j,len(k)-1)]==tk)
        for z in self.buckets[m]:
            if hits(self.rows[z][3]).any():
                return z
        hk = keys(bm(self.Hi,L[self.H]))
        unique,mult = np.unique(hk,return_counts=True)
        assert np.all(mult==mult[0])
        c = int(mult[0])*int(np.count_nonzero(hits(unique)))
        assert c and c%m==0 and self.size%c==0
        self.covered += self.size//c
        assert self.covered<=self.size
        z = len(self.rows)
        self.rows.append((x,m,c,unique))
        self.buckets[m].append(z)
        return z
    def complete(self,limit):
        for i in range(limit):
            if self.covered==self.size:
                return i
            self.add(mm(self.T[rng.integers(len(self.T))],self.H[rng.integers(len(self.H))]))
        assert self.covered==self.size,(self.covered,self.size,len(self.rows))
        return limit

J = Census(Tj,K,Jsize)
for x in kr:
    J.add(x)
jdraw = J.complete(2000)
print("J2 classes",len(J.rows),"covered",J.covered,"random draws",jdraw,flush=True)
G = Census(Tg,B,S)
hit = set()
hrows = []
for x,m,ch,_ in J.rows:
    z = G.add(x)
    hit.add(z)
    assert G.rows[z][1]==m and G.rows[z][2]%ch==0
    hrows.append((m,ch))
for x in br:
    G.add(x)
U,ur = small_group([g for i,g in enumerate(gg) if i%2==0],4096)
for x in ur:
    G.add(x)
# In particular seed the possibly rare semisimple class centralized by SL3(4).
G.add(D)
print("After subgroup fusions: classes",len(G.rows),"ambient mass",G.covered,flush=True)
gdraw = G.complete(2000)
print("G2(4) classes",len(G.rows),"covered",G.covered,"random draws",gdraw,flush=True)

grows = [(m,c) for x,m,c,_ in G.rows]
def bound():
    adj = [[j for j,(mh,ch) in enumerate(hrows) if mh==m and c%ch==0]
           for m,c in grows]
    owner = {}
    def augment(i,seen):
        for j in adj[i]:
            if j not in seen:
                seen.add(j)
                if j not in owner or augment(owner[j],seen):
                    owner[j] = i
                    return True
        return False
    return sum((Fraction(1,grows[i][1]) for i in sorted(range(len(grows)),key=lambda i:grows[i][1])
                if not augment(i,set())),Fraction())

missing, fixed_spectrum = Counter(),Counter()
for i,(x,m,c,_) in enumerate(G.rows):
    f = int(np.count_nonzero(np.all(np.sort(perm(x)[jdom],axis=1)==jdom,axis=1)))
    assert bool(f)==(i in hit)
    fixed_spectrum[f] += S//c
    if not f:
        missing[m,c] += 1
assert sum(f*n for f,n in fixed_spectrum.items())==S
exact = sum((Fraction(n,c) for (m,c),n in missing.items()),Fraction())
assert exact*S==fixed_spectrum[0] and bound()<=exact
print("G2(4)/J2: degree",len(jdom),"matching",bound(),"exact",exact,
      "D",fixed_spectrum[0],"gap",exact-target)
print("Missing (order,centralizer,multiplicity):",sorted((*k,v) for k,v in missing.items()))
print("Ambient (order,centralizer,multiplicity):",sorted((*k,v) for k,v in Counter(grows).items()))
print("J2 (order,centralizer,multiplicity):",sorted((*k,v) for k,v in Counter(hrows).items()))
```
