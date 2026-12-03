```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
import numpy as np

# Fuse the rank-one exceptional maximal subgroups directly in G2(3).
# Rather than choosing one copy from a list, fix a Sylow 7 or 13 and
# search all (2,3,p) generating pairs with that fixed p-element.
G = 4245696
I = np.eye(8, dtype=np.uint8)
flip = np.arange(8)^4
def mul(a,b):
    return (a@b)%3
def inv(a):
    b = a.swapaxes(-1,-2)
    return b[...,flip,:][...,:,flip]
def power(a,k):
    b = I
    while k:
        if k&1:
            b = mul(b,a)
        k >>= 1
        a = mul(a,a)
    return b
def order(a):
    b = I
    for o in range(1,14):
        b = mul(b,a)
        if np.array_equal(b,I):
            return o
    raise ArithmeticError("order outside verified G2(3) spectrum")
def keys(a):
    return [b.tobytes() for b in a]
def arr(kk):
    return np.frombuffer(b"".join(kk),dtype=np.uint8).reshape(-1,8,8)
def close(gs,cap):
    seen = {I.tobytes()}
    front = I[None,:,:]
    while len(front):
        new = set()
        for g in gs:
            new.update(keys(mul(front,g)))
        new -= seen
        seen.update(new)
        if len(seen)>cap:
            return None
        front = arr(sorted(new))
    return arr(sorted(seen))
def root(i,j):
    b = I.copy()
    b[i,j],b[j^4,i^4] = 1,2
    return b
a = mul(root(0,1),mul(root(2,3),root(2,7)))
b = root(1,2)
gg = [a,b,a.T.copy(),b.T.copy()]

digits = 3**np.arange(8,dtype=np.int32)
V = (np.arange(6561)[:,None]//digits%3).astype(np.uint8)
canon = np.minimum(np.arange(6561),(2*V%3)@digits)
def perm(g):
    return canon[mul(V,g.T)@digits]
pp = [perm(g) for g in gg]
line = ((np.arange(6561)==canon)&(np.arange(6561)!=0)&(V[:,3]==V[:,7]))
norm = np.sum(V[:,:4]*V[:,4:],axis=1)%3

def orbit_stabilizer(x):
    trans = {x:I}
    pts = [x]
    for v in pts:
        for p,g in zip(pp,gg):
            w = int(p[v])
            if w not in trans:
                trans[w] = mul(g,trans[v])
                pts.append(w)
    hsize,rem = divmod(G,len(pts))
    assert rem==0
    hg,H,ix = [],I[None,:,:],{I.tobytes()}
    for v in pts:
        for p,g in zip(pp,gg):
            h = mul(inv(trans[int(p[v])]),mul(g,trans[v]))
            if h.tobytes() not in ix:
                hg.append(h)
                H = close(hg,hsize)
                assert H is not None
                ix = set(keys(H))
        if len(ix)==hsize:
            break
    assert len(ix)==hsize
    return trans,H

base = int(np.flatnonzero(line & (norm==0))[0])
trans,P = orbit_stabilizer(base)
T = np.stack(list(trans.values()))
assert len(T)==364
Pi,Ti = inv(P),inv(T)

lookup = {}
parent = []
def identify(x):
    k = x.tobytes()
    if k in lookup:
        return lookup[k]
    xt = keys(mul(Ti,mul(x,T)))
    j = next((lookup[y] for y in xt if y in lookup),None)
    if j is not None:
        return j
    xp = set(keys(mul(Pi,mul(x,P))))
    n = sum(y in xp for y in xt)
    c,r = divmod(n*len(P),len(xp))
    assert r==0 and c>0 and G%c==0
    j = len(parent)
    lookup.update(dict.fromkeys(xp,j))
    parent.append((order(x),c))
    return j

def transporters(x,images):
    # G = disjoint union tP. For g=t*h^-1, x^g=y iff x^t=y^h.
    hit = defaultdict(list)
    for i,k in enumerate(keys(mul(Ti,mul(x,T)))):
        hit[k].append(i)
    blocks = []
    for y in images:
        ti,hi = [],[]
        for j,k in enumerate(keys(mul(Pi,mul(y,P)))):
            for i in hit.get(k,()):
                ti.append(i)
                hi.append(j)
        if ti:
            blocks.append(mul(T[ti],Pi[hi]))
    H = np.concatenate(blocks)
    assert len(set(keys(H)))==len(H)
    return H

def gens(H):
    gs,seen = [],{I.tobytes()}
    for x in H:
        if x.tobytes() not in seen:
            gs.append(x)
            h = close(gs,len(H))
            assert h is not None
            seen = set(keys(h))
        if len(seen)==len(H):
            break
    assert seen==set(keys(H))
    return gs

def fusion(title,H,gs):
    ix = {k:i for i,k in enumerate(keys(H))}
    perms = [[ix[k] for k in keys(mul(inv(g),mul(H,g)))] for g in gs]
    seen,image,cs = set(),set(),[]
    for i,x in enumerate(H):
        if i in seen:
            continue
        orb = [i]
        seen.add(i)
        for v in orb:
            for p in perms:
                w = p[v]
                if w not in seen:
                    seen.add(w)
                    orb.append(w)
        j = identify(x)
        assert parent[j][1]%(len(H)//len(orb))==0
        image.add(j)
        cs.append(len(orb))
    delta = 1-sum(Q(1,parent[j][1]) for j in image)
    D = G*delta
    assert D.denominator==1
    print(title,"|H|",len(H),"degree",G//len(H),"H/image classes",
          (len(cs),len(image)),"D",D,"delta",delta,"margin",325*D-89*G,
          "image",sorted(Counter(parent[j] for j in image).items()),flush=True)
    return cs

def simple_from_class_sizes(cs):
    # Any normal subgroup includes the identity and is a union of classes.
    assert cs.count(1)==1
    poss = {1}
    for size in cs:
        if size!=1:
            poss |= {a+size for a in poss}
    n = sum(cs)
    return not any(1<a<n and n%a==0 for a in poss)

# Enumerate the unique parent involution class by conjugation.
z = power(mul(a,mul(inv(a.T),a)),2)
assert order(z)==2
todo = [z]
iv = {z.tobytes()}
for x in todo:
    for g in gg:
        y = mul(inv(g),mul(x,g))
        if y.tobytes() not in iv:
            iv.add(y.tobytes())
            todo.append(y)
invol = np.stack(todo)
assert len(invol)*576==G

rng = np.random.default_rng(325)
x = I
prime = {}
for step in range(3000):
    for j in rng.integers(4,size=9):
        x = mul(x,gg[j])
    o = order(x)
    if o in (7,13):
        prime[o] = x
    if len(prime)==2:
        break
assert set(prime)=={7,13}

for p,ksize in [(13,1092),(7,504)]:
    t = prime[p]
    N = transporters(t,[power(t,j) for j in range(1,p)])
    assert len(N)==6*p
    st = mul(invol,t)
    good = invol[np.all(mul(st,mul(st,st))==I,axis=(1,2))]
    left = set(keys(good))
    nc,found = 0,0
    while left:
        k = min(left)
        s = arr([k])[0]
        # Conjugation by t leaves the product-order condition unchanged.
        left -= {mul(inv(power(t,i)),mul(s,power(t,i))).tobytes() for i in range(p)}
        nc += 1
        K = close([s,t],ksize)
        if K is None or len(K)!=ksize:
            continue
        found += 1
        ix = set(keys(K))
        normal = []
        for n in N:
            h = mul(inv(n),mul(s,n))
            if h.tobytes() in ix:
                normal.append(n)
            # If another tested involution belongs to K^n, it cannot
            # generate a different group of order |K| together with t.
            left.difference_update(keys(mul(inv(n),mul(K,n))))
        cs = fusion("G2(3) simple (2,3,%d) subgroup #%d"%(p,found),K,[s,t])
        assert simple_from_class_sizes(cs)
        ni = sum(n.tobytes() in ix for n in normal)
        hsize,r = divmod(len(K)*len(normal),ni)
        assert r==0
        ex = [n for n in normal if n.tobytes() not in ix]
        H = close([s,t]+ex,hsize)
        assert H is not None and len(H)==hsize
        if hsize!=len(K):
            fusion("G2(3) full normalizer of the preceding subgroup",H,gens(H))
    print("Fixed order",p,"involutions satisfying (s*t)^3=1",len(good),
          "searches after conjugacy pruning",nc,"normalizer orbits of copies",found,
          flush=True)

# Any elementary-abelian 2^3 whose normalizer permutes its seven
# eigenlines transitively with a 7-element must give one of these frames:
# its lines are mutually perpendicular and form a single orbit under t.
t = prime[7]
pt = perm(t)
frames = []
left = set(map(int,np.flatnonzero(line & (norm!=0))))
while left:
    i = min(left)
    orb = [i]
    j = int(pt[i])
    while j!=i:
        orb.append(j)
        j = int(pt[j])
    left.difference_update(orb)
    if len(orb)==7:
        vs = V[orb]
        gram = mul(vs,vs[:,flip].T)
        if np.array_equal(gram,np.diag(np.diag(gram))):
            frames.append(tuple(sorted(orb)))
print("Orthogonal 7-cyclic frames",len(frames),Counter(int(norm[f[0]]) for f in frames),
      flush=True)
N = transporters(t,[power(t,j) for j in range(1,7)])
frameleft = set(frames)
while frameleft:
    f = min(frameleft)
    frameleft -= {tuple(sorted(map(int,perm(n)[list(f)]))) for n in N}
    tr,H = orbit_stabilizer(f[0])
    blocks = []
    for y in f:
        m = mul(tr[y],H)
        v = mul(m,V[list(f)].T).transpose(0,2,1)
        hit = np.all(np.sort(canon[v@digits],axis=1)==np.array(f),axis=1)
        blocks.append(m[hit])
    K = np.concatenate(blocks)
    assert len(set(keys(K)))==len(K)
    fusion("G2(3) seven-line frame of common norm "+str(norm[f[0]]),K,gens(K))
```
