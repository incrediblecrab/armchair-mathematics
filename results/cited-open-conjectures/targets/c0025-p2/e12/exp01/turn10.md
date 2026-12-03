```python
import numpy as np
from fractions import Fraction
from math import gcd

# Can a seven-free stabilizer in Omega_8^+(2) meet two different
# order-15 classes? Missing the seven and two fifteens would suffice.
G = 174182400
E = np.arange(256, dtype=np.uint8)
V = np.arange(256) + 256*np.array([i.bit_count() % 2 for i in range(256)])
F = [511 ^ (1 << j) for j in range(9)]
def linear(cols):
    t = np.zeros(512, dtype=np.uint16)
    for i,c in enumerate(cols):
        n = 1 << i
        t[n:2*n] = t[:n] ^ c
    return (t[V] & 255).astype(np.uint8)
def reflect(r, z):
    return z ^ (r if (r & z).bit_count() % 2 else 0)
gens = [linear([F[i] for i in p]) for p in ([1,2,0,3,4,5,6,7,8], list(range(1,9))+[0])]
gens.append(np.array([reflect(63,reflect(3,int(v))) & 255 for v in V],dtype=np.uint8))
ig = [np.argsort(g).astype(np.uint8) for g in gens]
def mul(a,b):
    if a.ndim == 1:
        return a[b]
    return np.take_along_axis(a,np.broadcast_to(b,a.shape),axis=1)
def pw(a,k):
    z = E
    while k:
        if k & 1:
            z = mul(a,z)
        k >>= 1
        if k:
            a = mul(a,a)
    return z
def fromhex(s):
    return linear([int(s[i:i+3],16) for i in range(0,len(s),3)])
Y = [fromhex(s) for s in ("1fe1fb1f71fd1df1bf17f0ff1ef",
                          "1c21c41c81d01bf1e017f0ff1c1",
                          "1c21c41c81d01bf1e00ff1c117f")]
for y in Y:
    assert np.array_equal(pw(y,15),E) and all(not np.array_equal(pw(y,k),E) for k in (3,5))

# Eight independent vector images suffice to distinguish linear maps.
basis = 1 << np.arange(8)
def sid(y,order):
    return min(pw(y,j)[basis].tobytes() for j in range(1,order) if gcd(j,order)==1)
def rootdata(y):
    r = pw(y,5)
    roots, ts = [r],[E]
    ids = {sid(r,3):0}
    steps = [[] for _ in gens]
    for i,a in enumerate(roots):
        for j,(g,gi) in enumerate(zip(gens,ig)):
            b = g[a[gi]]
            k = sid(b,3)
            if k not in ids:
                ids[k] = len(roots)
                roots.append(b)
                ts.append(g[ts[i]])
            steps[j].append(ids[k])
    assert len(roots)==1120
    return np.array(roots),np.array(ts),ids,np.array(steps)
rd = [rootdata(y) for y in Y]
assert all(set(rd[a][2]).isdisjoint(rd[b][2]) for a in range(3) for b in range(a))
print("Order-15 class IDs 11,37,38 have pairwise disjoint cyclic-three orbits of sizes",
      [len(t[0]) for t in rd],flush=True)

def extensions(y,data):
    r,ts,ids,steps = data
    ti = np.argsort(ts,axis=1).astype(np.uint8)
    # Schreier generators for the stabilizer of the cyclic root of y.
    # Stop once the total possible number of extensions is reached:
    # each root orbit corresponds to exactly one order-15 element class,
    # hence all eight generators of each cyclic 15 are in that class.
    want = G//15//8//len(r)
    members = [y]
    found = {sid(y,15)}
    used = []
    for i in range(len(r)):
        for s,step in zip(gens,steps):
            t = ti[step[i]][s[ts[i]]]
            it = np.argsort(t).astype(np.uint8)
            assert sid(t[r[0][it]],3)==sid(r[0],3)
            if all(sid(t[b[it]],15) in found for b in members):
                continue
            used.append((t,it))
            for b in members:
                for h,ih in used:
                    v = h[b[ih]]
                    k = sid(v,15)
                    if k not in found:
                        found.add(k)
                        members.append(v)
            assert len(members)<=want
            if len(members)==want:
                return np.array(members)
    raise AssertionError(("incomplete cyclic extensions",len(members),want))
ext = [extensions(y,data) for y,data in zip(Y,rd)]
print("Cyclic-15 extensions per root:",[len(t) for t in ext],flush=True)

def has_seven(z):
    # Test the images of a basis under z^7; no probabilistic order test.
    pts = np.broadcast_to(basis,(len(z),len(basis)))
    rows = np.arange(len(z))[:,None]
    t = z[:,basis]
    moved = np.any(t!=pts,axis=1)
    for _ in range(6):
        t = z[rows,t]
    return moved & np.all(t==pts,axis=1)

def filter_pairs(x,y,order,seed,limit):
    if not len(y):
        return np.array([],dtype=int),0
    xp = [pw(x,i) for i in range(15)]
    yp = [pw(y,i) for i in range(1,order)]
    left = np.arange(len(y))
    for b in range(1,order):
        for a in range(1,15):
            if len(left):
                left = left[~has_seven(xp[a][yp[b-1][left]])]
    rng = np.random.default_rng(seed)
    nwords = 0
    while len(left) and nwords<limit:
        z = E
        for _ in range(int(rng.integers(2,8))):
            a,b = int(rng.integers(1,15)),int(rng.integers(1,order))
            z = mul(xp[a][yp[b-1][left]],z)
        left = left[~has_seven(z)]
        nwords += 1
    return left,nwords

labels = (11,37,38)
total_bad = 0
for a,b in ((0,1),(0,2),(1,2)):
    x = Y[a]
    r,ts,ids,_ = rd[b]
    ix = np.argsort(x).astype(np.uint8)
    step = np.array([ids[sid(x[v[ix]],3)] for v in r])
    seen,anchors,weights = set(),[],[]
    for i in range(len(r)):
        if i not in seen:
            j = i
            loop = []
            while j not in seen:
                loop.append(j)
                seen.add(j)
                j = int(step[j])
            assert j==i and 15%len(loop)==0
            anchors.append(i)
            weights.append(len(loop))
    left,_ = filter_pairs(x,r[anchors],3,224+a*3+b,140)
    print("Fixed class",labels[a],"partner class",labels[b],
          "root orbits under fixed fifteen",len(anchors),
          "orbits requiring order-15 extensions",len(left),flush=True)
    tested = (len(r)-sum(weights[k] for k in left))*len(ext[b])
    bad = 0
    worst = 0
    samples = []
    for k in left:
        j = anchors[k]
        t = ts[j]
        ti = np.argsort(t).astype(np.uint8)
        partners = t[ext[b][:,ti]]
        unresolved,words = filter_pairs(x,partners,15,224+j,240)
        worst = max(worst,words)
        bad += weights[k]*len(unresolved)
        tested += weights[k]*len(partners)
        if len(unresolved) and not samples:
            samples = partners[unresolved[0],basis].tolist()
    assert tested==G//15//8
    print("Cyclic partners covered",tested,"without a seven witness",bad,
          "maximum extra words",worst,"first unresolved binary columns",samples,flush=True)
    total_bad += bad
if total_bad==0:
    D0 = G//7 + 2*(G//15)
    print("Every seven-free stabilizer: D >=",D0,"delta >=",Fraction(D0,G),
          "325D0-89|G| =",325*D0-89*G)
else:
    print("Two-fifteens exclusion not certified; unresolved cyclic partners:",total_bad)
```
