```python
from itertools import product, combinations
from math import comb
from pathlib import Path
from tempfile import mkdtemp
from shutil import which
from importlib.util import find_spec
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

print("Graph engines:", {k: bool(find_spec(k)) for k in ("igraph", "pynauty", "rustworkx")},
      {k: which(k) for k in ("dreadnaut", "bliss", "g++")})
out = Path(mkdtemp(prefix="ru4060-", dir="."))
print("Experiment directory:", out, flush=True)

# Construct the Ree group as the graph-field fixed subgroup of F4(2).
# Coordinates are doubled so that even the half-integral roots are integral.
roots = set()
for i in range(4):
    for s in (-2, 2):
        v = [0]*4
        v[i] = s
        roots.add(tuple(v))
for i,j in combinations(range(4), 2):
    for s,t in product((-2,2), repeat=2):
        v = [0]*4
        v[i],v[j] = s,t
        roots.add(tuple(v))
roots.update(product((-1,1), repeat=4))
roots = sorted(roots)
idx = {a:i for i,a in enumerate(roots)}
A = [(0,2,-2,0), (0,0,2,-2), (0,0,0,2), (1,-1,-1,-1)]
def plus(a,b,n=1):
    return tuple(x+n*y for x,y in zip(a,b))
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def neg(a):
    return tuple(-x for x in a)
def simple_coords(a):
    x,y,z,t = a
    return ((x+y)//2, (2*x+y+z)//2, (3*x+y+z+t)//2, x)
def root_element(a):
    # Adjoint Chevalley root operator x_a(1), in characteristic two.
    c = simple_coords(a)
    assert tuple(sum(c[j]*A[j][i] for j in range(4)) for i in range(4)) == a
    h = sum((c[j]*dot(A[j],A[j])//dot(a,a) % 2) << (48+j) for j in range(4))
    cols = []
    for i,b in enumerate(roots):
        v = 1 << i
        if b == neg(a):
            v ^= h ^ (1 << idx[a])
        elif b != a:
            p = 0
            while plus(b,a,-p-1) in idx:
                p += 1
            j = 1
            while plus(b,a,j) in idx:
                if comb(p+j,j) % 2:
                    v ^= 1 << idx[plus(b,a,j)]
                j += 1
        cols.append(v)
    for j in range(4):
        k = 2*dot(a,A[j])//dot(A[j],A[j])
        cols.append((1 << (48+j)) ^ ((k % 2) << idx[a]))
    return cols
def act(m,v):
    w = 0
    while v:
        t = v & -v
        w ^= m[t.bit_length()-1]
        v ^= t
    return w
def mul(*args):
    m = args[-1]
    for n in reversed(args[:-1]):
        m = [act(n,v) for v in m]
    return m
xp = [root_element(a) for a in A]
w = [mul(x,root_element(neg(a)),x) for a,x in zip(A,xp)]
gens = [mul(xp[0],xp[3]),
        mul(xp[1],xp[2],root_element(plus(A[1],A[2]))),
        mul(w[0],w[3]), mul(w[1],w[2],w[1],w[2])]
v = 1 << idx[(2,2,0,0)]
points, labels = [v], {v:0}
for v in points:
    for m in gens:
        y = act(m,v)
        if y not in labels:
            labels[y] = len(points)
            points.append(y)
    if len(points)>4060:
        raise RuntimeError("unexpected highest-root orbit")
print("Octagon orbit:",len(points),flush=True)
assert len(points)==1755
P = np.array([[labels[act(m,v)] for v in points] for m in gens], dtype=np.int16)
np.save(out/"octagon.npy", P)
I = np.arange(1755, dtype=np.int16)
rng = np.random.default_rng(4060)
pool = [p for p in P] + [np.argsort(p).astype(np.int16) for p in P]
def randelt():
    h = I
    for j in rng.integers(len(pool),size=34):
        h = pool[j][h]
    return h
def order(h):
    x,n = h,1
    while not np.array_equal(x,I):
        x,n = h[x],n+1
        assert n<=64
    return n
def power(h,k):
    x = I
    while k:
        if k&1:
            x = h[x]
        h,k = h[h],k//2
    return x
a = None
invol = {}
for _ in range(450):
    h = randelt()
    o = order(h)
    if o==13:
        a = h
    if o%2==0:
        b = power(h,o//2)
        invol[int(np.sum(b==I))] = b
assert a is not None
print("Involution fixed-point counts found:", sorted(invol),flush=True)
lab = np.full(1755,-1,dtype=np.int16)
n = 0
for i in range(1755):
    if lab[i]<0:
        j = i
        while lab[j]<0:
            lab[j] = n
            j = a[j]
        n += 1
assert n==135

# On the 2304 suborbit the pair stabilizer is L2(25).2. Find its
# derived L2(25) through a 13-element and an involution. Its orbit
# unions on the octagon include the 780 common neighbours.
def orbit_of_subset(mask,limit):
    key = np.packbits(mask).tobytes()
    masks, seen, perms = [mask], {key:0}, []
    inv = [np.argsort(p) for p in P]
    for m in masks:
        row = []
        for u in inv:
            t = m[u]
            k = np.packbits(t).tobytes()
            if k not in seen:
                seen[k] = len(masks)
                masks.append(t)
                if len(masks)>limit:
                    return None
            row.append(seen[k])
        perms.append(row)
    return np.array(masks), np.array(perms,dtype=np.int16).T
found = False
seen_partitions = set()
for it in range(30000):
    u = randelt()
    b0 = list(invol.values())[it%len(invol)]
    b = u[b0[np.argsort(u)]]
    if np.array_equal(b[a[b]],np.argsort(a)):
        continue
    E = coo_matrix((np.ones(1755,dtype=bool),(lab,lab[b])),shape=(135,135))
    nc,parts = connected_components(E,directed=False)
    if not 2<=nc<=14:
        continue
    part = parts[lab]
    blocks = [part==j for j in range(nc)]
    sizes = tuple(sorted(int(k.sum()) for k in blocks))
    if sizes not in seen_partitions:
        print("13/involution orbit lengths:",sizes,flush=True)
        seen_partitions.add(sizes)
    for k in range(1,nc):
        for js in combinations(range(nc),k):
            if sum(int(blocks[j].sum()) for j in js)!=780:
                continue
            mask = np.logical_or.reduce([blocks[j] for j in js])
            result = orbit_of_subset(mask,2304)
            if result is None or len(result[0])!=2304:
                continue
            incidence,Q = result
            np.savez_compressed(out/"suborbits.npz", P=P,Q=Q,
                                incidence=incidence, a=a,b=b)
            print("Found octagon/2304-suborbit incidence:",incidence.shape,
                  "column sums",np.unique(incidence.sum(axis=0)),
                  "row sums",np.unique(incidence.sum(axis=1)),
                  "at trial",it,flush=True)
            found = True
            break
        if found: break
    if found: break
print("Recovered degree-4060 action restricted to H:",found)
```
