```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
import numpy as np

# Exact class fusion in 3D4(2). Use the actual inclusion of each subgroup
# in the triality-fixed D4 matrices, and a 7371-element transversal for B.
G = 211341312
rng = np.random.default_rng(325)
M = np.zeros((8,8), dtype=np.uint8)
for a,b in product(range(8), repeat=2):
    v,x,y = 0,a,b
    while y:
        if y&1:
            v ^= x
        x = (x<<1) ^ (11 if x&4 else 0)
        y >>= 1
    M[a,b] = v

shift = 3*np.arange(8,dtype=np.uint32)
def pack(a):
    return np.bitwise_or.reduce(a.astype(np.uint32)<<shift,axis=-1)
def unpack(a):
    return ((a[...,None]>>shift)&7).astype(np.uint8)
def prod(a,b):
    v = M[unpack(a)[..., :, :, None],unpack(b)[..., None, :, :]]
    return pack(np.bitwise_xor.reduce(v,axis=-2))
E = pack(np.eye(8,dtype=np.uint8))
flip = np.arange(8)^4
def inv(a):
    v = unpack(a).swapaxes(-1,-2)
    return pack(v[...,flip,:][...,:,flip])

ones = sum(1<<(3*i) for i in range(8))
def twice(a):
    return ((a & (3*ones))<<1) ^ (((a>>2)&ones)*3)
def multiples(a):
    b = twice(a)
    c = twice(b)
    return np.stack([np.zeros_like(a),a,b,a^b,c,c^a,c^b,c^a^b],axis=-1)
def rtab(b):
    s = multiples(b)
    k = np.arange(64)
    return s[::2,k&7] ^ s[1::2,k>>3]
def right(a,t):
    return (t[0,a&63] ^ t[1,(a>>6)&63] ^
            t[2,(a>>12)&63] ^ t[3,a>>18])
def keys(a):
    return [v.tobytes() for v in a]
def arr(kk):
    return np.frombuffer(b"".join(kk),dtype=np.uint32).reshape(-1,8)
def closure(gs,cap):
    start = E.tobytes()
    seen,front = {start},E[None,:]
    tabs = [rtab(g) for g in gs]
    while len(front):
        new = set()
        for t in tabs:
            new.update(keys(right(front,t)))
        new -= seen
        seen.update(new)
        assert len(seen)<=cap
        front = arr(sorted(new))
    return arr(sorted(seen))
def generators(H):
    gs,seen = [],{E.tobytes()}
    for h in H:
        if h.tobytes() not in seen:
            gs.append(h)
            seen = set(keys(closure(gs,len(H))))
        if len(seen)==len(H):
            break
    assert seen==set(keys(H))
    return gs
def power(a,k):
    b = E
    while k:
        if k&1:
            b = prod(b,a)
        k >>= 1
        a = prod(a,a)
    return b
def order(a):
    t = rtab(a)
    b = E
    for i in range(1,29):
        b = right(b,t)
        if np.array_equal(b,E):
            return i
    raise ArithmeticError("element order exceeds parent spectrum")

# x_root(t) for positive roots of D4 on the eight-dimensional module.
simple = np.array([[1,-1,0,0],[0,1,-1,0],[0,0,1,-1],[0,0,1,1]])
roots = {a:np.array(a)@simple for a in product(range(3),repeat=4)
         if sum((np.array(a)@simple)**2)==2}
def pair(a):
    i,j = np.flatnonzero(a)
    return int(i+4*(a[i]<0)),int(j+4*(a[j]>0))
def root(a,t):
    i,j = pair(a)
    x = unpack(E)
    x[i,j] = x[j^4,i^4] = t
    return pack(x)
diagram = [2,1,3,0]
rem = set(roots)
orbs = []
while rem:
    a = min(rem)
    orbit = []
    while a in rem:
        rem.remove(a)
        orbit.append(a)
        b = [0]*4
        for i,j in enumerate(diagram):
            b[j] = a[i]
        a = tuple(b)
    orbs.append(orbit)
orbs.sort(key=lambda o:(sum(o[0]),o[0]))
def folded(o,t):
    b = E
    for a in o:
        b = prod(b,root(roots[a],t))
        t = int(M[t,t])
    return b
rootgroups = [[folded(o,t) for t in range(8 if len(o)==3 else 2)] for o in orbs]
def unip(indices):
    a = E[None,:]
    for i in indices:
        a = np.concatenate([right(a,rtab(h)) for h in rootgroups[i]])
    return a
U = unip(range(6))
z = [1]
for _ in range(6):
    z.append(int(M[z[-1],2]))
ex = simple[0]+2*simple[2]+4*simple[3]
diag = np.r_[ex,-ex]
B = np.concatenate([right(U,rtab(pack(np.diag([z[(j*i)%7] for i in diag]))))
                    for j in range(7)])
assert len(set(keys(B))) == len(B) == 28672

def refl(a):
    i,j = pair(a)
    p = np.arange(8)
    p[i],p[j] = p[j],p[i]
    p[i^4],p[j^4] = p[j^4],p[i^4]
    return p
s0,s1,s2,s3 = map(refl,simple)
ws = [np.arange(8)]
seen = {tuple(ws[0])}
for p in ws:
    for s in (s1,s0[s2[s3]]):
        q = p[s]
        if tuple(q) not in seen:
            seen.add(tuple(q))
            ws.append(q)
assert len(ws)==12
T = []
pos = [0,1,2,3,7,6,5,4]
for w in ws:
    v = np.argsort(w)
    neg = []
    for i,o in enumerate(orbs):
        signs = {pos[v[a]]>pos[v[b]] for a,b in (pair(roots[k]) for k in o)}
        assert len(signs)==1
        if True in signs:
            neg.append(i)
    nw = pack(np.eye(8,dtype=np.uint8)[:,w])
    T.append(right(unip(neg),rtab(nw)))
T = np.concatenate(T)
assert len(T)*len(B)==G and len(set(keys(T)))==len(T)

class Conjugators:
    def __init__(self,gs):
        self.ig = inv(gs)
        self.rows = multiples(gs).transpose(1,0,2).copy().reshape(8,-1)
        self.base = 8*np.arange(len(gs),dtype=np.uint32)[:,None]
    def apply(self,x):
        a = right(self.ig,rtab(x))
        b = np.zeros_like(a)
        for j in range(8):
            b ^= self.rows[j,self.base+((a>>(3*j))&7)]
        return b

bc,tc = Conjugators(B),Conjugators(T)
lookup = {}
parent = []
def identify(x):
    k = x.tobytes()
    if k in lookup:
        return lookup[k]
    xt = keys(tc.apply(x))
    j = next((lookup[y] for y in xt if y in lookup),None)
    if j is not None:
        return j
    xb = set(keys(bc.apply(x)))
    count = sum(y in xb for y in xt)
    c,r = divmod(count*len(B),len(xb))
    assert r==0 and c>0 and G%c==0
    j = len(parent)
    lookup.update(dict.fromkeys(xb,j))
    parent.append((order(x),c))
    return j

def all_transporters(x,images):
    # g=t*b^-1 takes x to y iff x^t=y^b.
    xt = defaultdict(list)
    for i,k in enumerate(keys(tc.apply(x))):
        xt[k].append(i)
    blocks = []
    for y in images:
        ti,bi = [],[]
        for j,k in enumerate(keys(bc.apply(y))):
            if k in xt:
                for i in xt[k]:
                    ti.append(i)
                    bi.append(j)
        if ti:
            blocks.append(prod(T[ti],bc.ig[bi]))
    H = np.concatenate(blocks)
    assert len(set(keys(H)))==len(H)
    return H

def fusion(title,H,gs,expected):
    assert len(H)==expected
    ix = {k:i for i,k in enumerate(keys(H))}
    perms = []
    for g in gs:
        t = rtab(g)
        perms.append([ix[k] for k in keys(inv(right(inv(right(H,t)),t)))])
    used = set()
    image = set()
    hclasses = 0
    for i,x in enumerate(H):
        if i in used:
            continue
        orb = [i]
        used.add(i)
        for v in orb:
            for p in perms:
                y = p[v]
                if y not in used:
                    used.add(y)
                    orb.append(y)
        j = identify(x)
        assert len(H)%len(orb)==0 and parent[j][1]%(len(H)//len(orb))==0
        image.add(j)
        hclasses += 1
    delta = 1-sum(Q(1,parent[j][1]) for j in image)
    D = G*delta
    assert D.denominator==1
    print(title,"|H|",len(H),"degree",G//len(H),"class counts H/image",hclasses,len(image),
          "D",int(D),"delta",delta,"margin",325*int(D)-89*G,
          "image (order,centralizer):multiplicity",
          sorted(Counter(parent[j] for j in image).items()),flush=True)
    return image

short = next(o for o in orbs if sum(o[0])==1 and len(o)==3)
long = next(o for o in orbs if sum(o[0])==1 and len(o)==1)
def transpose(a):
    return pack(unpack(a).T)
def both(gs):
    return gs+[transpose(g) for g in gs]

gsg2 = both([folded(short,1),folded(long,1)])
fusion("3D4(2)/G2(2)",closure(gsg2,12096),gsg2,12096)
gsa1 = both([folded(short,t) for t in (1,2,4)]+[root(np.array([1,1,0,0]),1)])
fusion("3D4(2)/(S3 x L2(8))",closure(gsa1,3024),gsa1,3024)

# Find exact representatives of particular semisimple classes. Randomness
# is used only to find matrices; orders and centralizers certify each hit.
gg = both([folded(short,t) for t in (1,2,4)]+[folded(long,1)])
tabs = [rtab(g) for g in gg]
wanted = {(3,648),(7,49),(13,13)}
found = {}
x = E
for step in range(3000):
    for j in rng.integers(len(tabs),size=10):
        x = right(x,tabs[j])
    o = order(x)
    for p,c in sorted(wanted-set(found)):
        if o%p==0:
            y = power(x,o//p)
            if parent[identify(y)]==(p,c):
                found[p,c] = y
    if len(found)==len(wanted):
        break
assert set(found)==wanted
split7 = pack(np.diag([z[i%7] for i in diag]))
assert parent[identify(split7)]==(7,1176)
for title,x,p,expected in [
    ("3D4(2)/((7 x L3(2)):2)",split7,7,2352),
    ("3D4(2)/N(3)",found[3,648],3,1296),
    ("3D4(2)/(13:4)",found[13,13],13,52)]:
    H = all_transporters(x,[power(x,j) for j in range(1,p)])
    fusion(title,H,generators(H),expected)

x = found[7,49]
A = all_transporters(x,[x])
assert len(A)==49 and all(order(y) in (1,7) for y in A)
# For regular x, a conjugator sending x into A sends C_G(x)=A
# onto A, since all of A commutes with the image.
assert all(np.array_equal(prod(a,b),prod(b,a)) for a in generators(A) for b in A)
H = all_transporters(x,[a for a in A if not np.array_equal(a,E)])
fusion("3D4(2)/(7^2:SL2(3))",H,generators(H),1176)
print("Verified ordinary parent classes so far",sorted(Counter(parent).items()),
      "mass",sum(Q(1,c) for o,c in parent),flush=True)
```
