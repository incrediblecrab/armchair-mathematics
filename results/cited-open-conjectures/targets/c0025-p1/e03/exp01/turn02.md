```python
from pathlib import Path
from tempfile import mkdtemp
import shutil, sys

work = Path(mkdtemp(prefix="f4cosets-", dir=".")).resolve()
print("Work directory:", work)
print("Local compilers:", [(x, shutil.which(x)) for x in ("g++", "clang++")])
src = r'''
from itertools import product, combinations
import numpy as np
from sympy import Matrix

def unit(i):
    return tuple(int(i==j) for j in range(4))
def add(a,b,k=1):
    return tuple(x+k*y for x,y in zip(a,b))
def scale(a,k):
    return tuple(k*x for x in a)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
e = [unit(i) for i in range(4)]
axes = [scale(x,s) for x in e for s in (2,-2)]
half = list(product((1,-1), repeat=4))
short = axes + half
long = [add(scale(e[i],s),scale(e[j],t))
        for i,j in combinations(range(4),2) for s,t in product((2,-2),repeat=2)]
roots = set(short+long)
a = [add(scale(e[1],2),e[2],-2), add(scale(e[2],2),e[3],-2),
     scale(e[3],2), (1,-1,-1,-1)]
b = [add(scale(e[0],2),e[1],-2), a[0],a[1],a[2]]
coroots = [scale0 for scale0 in (add(e[1],e[2],-1),add(e[2],e[3],-1),a[2],a[3])]
inv = Matrix(coroots).T.inv()
hcols = {}
for r in short:
    c = list(map(int,inv*Matrix(r)))
    assert not(c[0]%2 or c[1]%2)
    hcols[r] = sum((v%2)<<(24+i) for i,v in enumerate(c[2:]))
I = tuple(1<<j for j in range(26))
def rootmat(r):
    M = list(I)
    for i,s in enumerate(short):
        if s == scale(r,-1):
            M[i] ^= hcols[r] ^ (1<<short.index(r))
        else:
            p = int(add(s,r,-1) in roots)
            if add(s,r,-2) in roots: p=2
            from math import comb
            for k in (1,2):
                t = add(s,r,k)
                if t in roots and comb(p+k,k)%2:
                    M[i] ^= 1<<short.index(t)
    for j,c in enumerate(coroots[2:]):
        if (dot(r,c)//2)%2:
            M[24+j] ^= 1<<short.index(r)
    return tuple(M)
def image(M,x):
    y = 0
    while x:
        bit = x & -x
        y ^= M[bit.bit_length()-1]
        x ^= bit
    return y
def mul(A,B):
    return tuple(image(A,x) for x in B)
def gens(simples):
    return [rootmat(scale(r,s)) for r in simples for s in (1,-1)]
Ggens, Hgens = gens(a),gens(b)
assert all(mul(M,M)==I for M in Ggens+Hgens)
v0 = 1<<24
assert all(image(M,v0)==v0 for M in Hgens)
# Quotient of the invariant 9-space <e_(+-e_i),h_(e4)> by its fixed line.
assert all(not(x & ~((1<<24)|255)) for M in Hgens for x in M[:8])
H8 = [tuple(x&255 for x in M[:8]) for M in Hgens]
def symp(x,y):
    return ((x & (((y & 85)<<1)|((y & 170)>>1))).bit_count() & 1)
assert all(symp(M[i],M[j])==int((i^1)==j) for M in H8 for i in range(8) for j in range(8))
def lut(M):
    T = []
    for k in range(0,len(M),8):
        t = [0]
        for c in M[k:k+8]:
            t.extend([z^c for z in t])
        T.append(np.array(t,dtype=np.uint32))
    return T
def batch(T,X):
    y = T[0][X & 255]
    for j,t in enumerate(T[1:],1):
        y ^= t[(X>>(8*j))&255]
    return y
def orbit():
    tables = [lut(M) for M in Ggens]
    X = np.array([v0],dtype=np.uint32)
    while True:
        Y = np.unique(np.concatenate([X]+[batch(T,X) for T in tables]))
        if Y.size==X.size: return Y
        X = Y
'''
(work / "f4model.py").write_text(src)
sys.path.insert(0,str(work))
import f4model as m
X = m.orbit()
print("Orbit of h_(e4):", X.size, "expected", 69888)
assert X.size == 69888
m.np.save(work / "points.npy", X)
print("Fixed cosets of the eight standard simple-root generators:",
      [int((m.batch(m.lut(g),X)==X).sum()) for g in m.Ggens])
```
