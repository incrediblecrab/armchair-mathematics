```python
from itertools import product, combinations
from pathlib import Path
from tempfile import mkdtemp
import numpy as np

# Adjoint Chevalley module over F_2. Coordinates of roots are doubled.
short = [tuple(2*s if j == i else 0 for j in range(4))
         for i in range(4) for s in (1, -1)]
long = [tuple(a if k == i else b if k == j else 0 for k in range(4))
        for i, j in combinations(range(4), 2) for a, b in product((2, -2), repeat=2)]
roots = short + long + list(product((1, -1), repeat=4))
pos = {r: i for i, r in enumerate(roots)}
simple = [(0,2,-2,0), (0,0,2,-2), (0,0,0,2), (1,-1,-1,-1)]
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def add(x,y,k=1): return tuple(a+k*b for a,b in zip(x,y))
def pair(r,s): return 2*dot(r,s)//dot(s,s)
from sympy import Matrix
def coroot(r): return Matrix([8*x//dot(r,r) for x in r])
cinv = Matrix.hstack(*(coroot(r) for r in simple)).inv()
def hmask(r):
    coeff = cinv*coroot(r)
    assert all(x.is_Integer for x in coeff)
    return sum((int(x)%2) << (48+j) for j,x in enumerate(coeff))

from math import comb
def xroot(a):
    cols = [1 << i for i in range(52)]
    for i,b in enumerate(roots):
        if b == tuple(-v for v in a):
            cols[i] ^= hmask(a) ^ (1 << pos[a])
        elif b != a:
            p = 0
            while add(b,a,-p-1) in pos: p += 1
            k = 1
            while (v := add(b,a,k)) in pos:
                if comb(p+k,k)%2: cols[i] ^= 1 << pos[v]
                k += 1
    for j,s in enumerate(simple):
        if pair(a,s)%2: cols[48+j] ^= 1 << pos[a]
    return cols

def chunks(cols):
    out = []
    for i in range(0,len(cols),8):
        t = [0]
        for c in cols[i:i+8]: t += [a^c for a in t]
        out.append(t)
    return out
def act(t,v):
    return (t[0][v&255] ^ t[1][(v>>8)&255] ^ t[2][(v>>16)&255] ^
            t[3][(v>>24)&255] ^ t[4][(v>>32)&255] ^ t[5][(v>>40)&255] ^
            t[6][v>>48])

# This toral vector is annihilated by precisely the B4 roots.
R = short + long
hs = [k << 48 for k in range(1,16) if
      {a for a in roots if sum(pair(a,s) for j,s in enumerate(simple) if k>>j&1)%2 == 0}
      == set(R)]
assert len(hs) == 1
base = hs[0]
gens = [chunks(xroot(a)) for s in simple for a in (s,tuple(-v for v in s))]
points, index = [base], {base:0}
for v in points:
    for t in gens:
        w = act(t,v)
        if w not in index:
            index[w] = len(points)
            points.append(w)
assert len(points) == 69888
print("F4 orbit:",len(points),"toral base point:",base >> 48)

# Use the eight positive/negative simple B4 root generators.
bs = [(2,-2,0,0), (0,2,-2,0), (0,0,2,-2), (0,0,0,2)]
br = [a for s in bs for a in (s,tuple(-v for v in s))]
weights = short
perms, mats = [], []
for a in br:
    t = chunks(xroot(a))
    p = np.fromiter((index[act(t,v)] for v in points),dtype=np.int32,count=len(points))
    assert p[0] == 0 and np.array_equal(p[p],np.arange(len(p)))
    perms.append(p)
    # The B4 -> C4 isogeny doubles short roots on the natural Sp8 module.
    m = []
    for j,w in enumerate(weights):
        u = add(w,a,2 if a in short else 1)
        m.append((1<<j) ^ ((1<<weights.index(u)) if u in weights else 0))
    mats.append(m)

def mv(m,v):
    w = 0
    while v:
        b = v & -v
        w ^= m[b.bit_length()-1]
        v ^= b
    return w
def form(x,y):
    return ((((x&85)<<1) ^ ((x&170)>>1)) & y).bit_count()%2
for m in mats:
    assert all(form(m[i],m[j]) == (i^1 == j) for i in range(8) for j in range(8))
vec = [1]
seen = {1}
for v in vec:
    for m in mats:
        w = mv(m,v)
        if w not in seen: vec.append(w); seen.add(w)
assert len(vec) == 255
# Long symplectic root element is a transvection. Its conjugates therefore
# supply all symplectic transvections and generate Sp8(2).
assert all(mats[6][i] == ((1<<i) ^ ((1<<6) if i == 7 else 0)) for i in range(8))
where = Path(mkdtemp(prefix="f4-sp8-",dir=Path.cwd()))
np.savez_compressed(where/"action.npz",perms=np.array(perms),mats=np.array(mats,np.uint8))
print("Natural vector orbit:",len(vec),"exact stabilizer order:",3311126603366400//len(points))
print("Action artifact:",where/"action.npz")
```
