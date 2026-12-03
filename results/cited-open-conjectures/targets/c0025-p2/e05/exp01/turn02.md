```python
import base64, random, zlib
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 19
    return r

M = np.array([[mul(a,b) for b in range(16)] for a in range(16)])
bar = M[M.diagonal(), M.diagonal()]
pts = np.array([(1,a,b) for a,b in product(range(16), repeat=2)] +
               [(0,1,a) for a in range(16)] + [(0,0,1)])
perp = np.bitwise_xor.reduce(M[pts[:,None,:], bar[pts[None,:,:]]], axis=2) == 0
iso = np.flatnonzero(perp.diagonal())
ani = np.flatnonzero(~perp.diagonal())
bases = [(a,b,c) for a in ani for b,c in combinations(ani[(ani>a)&perp[a,ani]],2)
         if perp[b,c]]
blocks = np.array([perp[[a,b,c]][:,iso].any(axis=0) for a,b,c in bases], np.int16)
assert blocks.shape == (416,65) and np.all(blocks.sum(axis=1)==15)
A = blocks @ blocks.T == 3
assert np.all(A.sum(axis=1)==100)
print("G2(4) graph constructed:", A.shape, flush=True)

n = len(A)
I = np.arange(n, dtype=np.uint16)
adj = [sum(1 << int(j) for j in np.flatnonzero(row)) for row in A]
def refine(part):
    while True:
        masks = [sum(1 << j for j in cell) for cell in part]
        new = []
        for cell in part:
            if len(cell)==1:
                new.append(cell)
                continue
            buckets = {}
            for j in cell:
                sig = tuple((adj[j]&m).bit_count() for m in masks)
                buckets.setdefault(sig, []).append(j)
            new.extend(buckets[k] for k in sorted(buckets))
        if len(new)==len(part):
            return new
        part = new

def split(part,i,v):
    return refine(part[:i]+[[v],[x for x in part[i] if x!=v]]+part[i+1:])

root = [list(range(n))]
p = root
levels = []
while len(p)<n:
    i = min((i for i in range(len(p)) if len(p[i])>1), key=lambda i:len(p[i]))
    q = split(p,i,p[i][0])
    levels.append((i,tuple(map(len,q))))
    p=q
src = np.array([x[0] for x in p])
rng = random.Random(416)
def automorphism(p, depth=0):
    if depth==len(levels):
        v = I.copy()
        v[src] = [x[0] for x in p]
        return v if np.array_equal(A,A[np.ix_(v,v)]) else None
    i, shape = levels[depth]
    for v in rng.sample(p[i],len(p[i])):
        q=split(p,i,v)
        if tuple(map(len,q))==shape:
            ans=automorphism(q,depth+1)
            if ans is not None:
                return ans
    return None

gs = []
for k in range(10):
    a,b = automorphism(root),automorphism(root)
    g = a[b[np.argsort(a)[np.argsort(b)]]]
    gs.append(Permutation(g.tolist()))
    G = PermutationGroup(gs)
    order = int(G.order())
    print("commutator subgroup generated so far:", order, flush=True)
    if order==251596800:
        break
assert order==251596800 and G.is_transitive() and G.base[0]==0
for g in gs:
    raw = np.array(g.array_form,dtype="<u2").tobytes()
    print("generator:",base64.b85encode(zlib.compress(raw)).decode(),flush=True)

trans = [[np.array(t.array_form,np.uint16) for t in level.values()]
         for level in G.basic_transversals[1:]]
def products(levels):
    if not levels:
        yield I
    else:
        for p in products(levels[:-1]):
            for q in levels[-1]:
                yield p[q]
i=len(trans)
while i and prod(map(len,trans[i-1:]))<=4096:
    i-=1
tails=np.array(list(products(trans[i:])))
hist=np.zeros(n+1,dtype=np.int64)
for p in products(trans[:i]):
    hist+=np.bincount(np.sum(tails==np.argsort(p).astype(np.uint16),axis=1),
                      minlength=n+1)
assert sum(hist)==604800 and hist[0]==0
fixed_mass=sum(Fraction(int(hist[j]),604800*j) for j in range(1,n+1))
delta=1-fixed_mass
print("H fixed-point histogram:",{j:int(x) for j,x in enumerate(hist) if x})
print("exact delta, count, excess:",delta,delta*order,delta-Fraction(89,325))
```
