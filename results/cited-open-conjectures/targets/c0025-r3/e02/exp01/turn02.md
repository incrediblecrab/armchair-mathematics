```python
from pathlib import Path
from importlib.util import find_spec
from ctypes.util import find_library
from itertools import product, combinations
from collections import deque
from fractions import Fraction
import numpy as np
from sympy import Matrix

print("Offline table resources:",
      {m: find_spec(m) is not None for m in ("sage", "libgap", "gappy")},
      "libgap:", find_library("gap"))
for base in (Path.cwd(), Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg"),
             Path("/opt/homebrew/share/gap/pkg"), Path("/usr/share/sagemath")):
    if base.is_dir():
        print("table packages in", base, [p.name for p in base.glob("*[cC][tT][bB][lL]*")])

# Model G on the split Chevalley Lie algebra, with doubled root coordinates.
# In characteristic two the signs of Chevalley structure constants disappear.
from math import comb
unit = np.eye(4, dtype=int)
br = {tuple(2*s*unit[i]) for i in range(4) for s in (-1, 1)}
br |= {tuple(2*(s*unit[i]+t*unit[j])) for i,j in combinations(range(4),2)
       for s,t in product((-1,1), repeat=2)}
roots = sorted(br | set(product((-1,1), repeat=4)))
ri = {r:i for i,r in enumerate(roots)}
neg = lambda r: tuple(-v for v in r)
simple = [(0,2,-2,0), (0,0,2,-2), (0,0,0,2), (1,-1,-1,-1)]
def coroot(r):
    return Matrix([8*x//sum(v*v for v in r) for x in r])
CB = Matrix.hstack(*(coroot(r) for r in simple))
CBi = CB.inv()
def shift(b,a,k):
    return tuple(x+k*y for x,y in zip(b,a))
def root_matrix(a):
    ah = CBi*coroot(a)
    assert all(v.is_Integer for v in ah)
    ha = sum((int(v)%2) << (48+j) for j,v in enumerate(ah))
    out = []
    for i,b in enumerate(roots):
        v = 1 << i
        if b == neg(a):
            v ^= ha ^ (1 << ri[a])
        elif b != a:
            p = 0
            while shift(b,a,-p-1) in ri:
                p += 1
            k = 1
            while shift(b,a,k) in ri:
                if comb(p+k,k) % 2:
                    v ^= 1 << ri[shift(b,a,k)]
                k += 1
        out.append(v)
    for j in range(4):
        pairing = Matrix(a).dot(CB[:,j])/4
        assert pairing.is_Integer
        out.append((1 << (48+j)) ^ ((int(pairing)%2) << ri[a]))
    return out

def apply(cols, x):
    y = 0
    while x:
        bit = x & -x
        y ^= cols[bit.bit_length()-1]
        x ^= bit
    return y
def lookup(cols):
    tabs = []
    for j in range(0,len(cols),8):
        tab = [0]*256
        for i in range(1,256):
            k = (i & -i).bit_length()-1
            tab[i] = tab[i & (i-1)] ^ (cols[j+k] if j+k < len(cols) else 0)
        tabs.append(np.array(tab, dtype=np.uint64))
    return tabs
def act(tabs, xs):
    y = np.zeros_like(xs)
    for j,t in enumerate(tabs):
        y ^= t[(xs >> (8*j)).astype(np.uint8)]
    return y

bs = [(2,-2,0,0), *simple[:3]]
hg = [a for s in bs for a in (s,neg(s))]
fg = [a for s in simple for a in (s,neg(s))]
mat = {a:root_matrix(a) for a in set(fg+hg)}
tabs = {a:lookup(c) for a,c in mat.items()}
v0, = [v << 48 for v in range(1,16)
       if all(apply(mat[a], v << 48) == v << 48 for a in hg)]
pts = np.array([v0], dtype=np.uint64)
front = pts
while len(front):
    new = np.unique(np.concatenate([act(tabs[a],front) for a in fg]))
    front = np.setdiff1d(new,pts, assume_unique=True)
    pts = np.union1d(pts,front)
assert len(pts) == 69888
print("Toral vector, orbit size:", hex(v0), len(pts))

# The B4 -> C4 isogeny over F2 sends short B roots to long C roots.
# Pair coordinate i with i+4 in the natural eight-dimensional space.
def symroot(a):
    M = [1 << i for i in range(8)]
    p = [i+(4 if x<0 else 0) for i,x in enumerate(a) if x]
    if len(p)==1:
        i, = p
        M[i^4] ^= 1 << i
    else:
        i,j = p
        M[i^4] ^= 1 << j
        M[j^4] ^= 1 << i
    return M
nat = [symroot(a) for a in hg]
per = []
for a in hg:
    image = act(tabs[a],pts)
    p = np.searchsorted(pts,image).astype(np.int32)
    assert np.array_equal(pts[p],image)
    per.append(p)
idx = np.arange(len(pts),dtype=np.int32)
T = {8: per[hg.index((0,0,0,2))]}
q = deque(T)
while q:
    v = q.popleft()
    for M,p in zip(nat,per):
        w = apply(M,v)
        if w not in T:
            T[w] = p[T[v][p]]
            q.append(w)
assert len(T)==255
def B(x,y):
    return ((x & (((y & 15)<<4) | (y>>4))).bit_count() & 1)
def fixed(cols):
    cols = list(cols)
    p = idx
    for i in range(8):
        x,y = cols[i], 1<<i
        if x==y:
            continue
        if B(x,y):
            vs = [x^y]
        else:
            z = next(z for z in range(1,256)
                     if B(x,z) and B(y,z) and
                     all(B(z^y,1<<j)==0 for j in range(i)))
            vs = [x^z,z^y]
        for v in vs:
            cols = [b^v if B(b,v) else b for b in cols]
            p = T[v][p]
    assert cols == [1<<i for i in range(8)]
    return int(np.count_nonzero(p==idx))
assert all(fixed(M)==np.count_nonzero(p==idx) for M,p in zip(nat,per))
print("Coset fixed counts: identity, short B root, long B root:",
      len(idx),fixed(nat[-2]),fixed(nat[0]))
print("Exact lower bound already excludes a counterexample:",
      Fraction(127696,464373)-Fraction(89,325))
```
