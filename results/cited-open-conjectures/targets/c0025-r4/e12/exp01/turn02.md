```python
from collections import Counter
from fractions import Fraction
from functools import reduce
from operator import xor
from pathlib import Path
from random import Random
import sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

# Independent degree-6336 computation: construct the cosets and their
# transporters. No unitary class parametrization or splitting formula is used.
n = 6
N = 1451520
degree = 6336
G = degree*N
sw = np.arange(n) ^ 1
J = np.eye(n, dtype=np.uint8)[sw]
I = np.eye(n, dtype=np.uint8)
sh = np.arange(n, dtype=np.uint64)*6
V = np.arange(64, dtype=np.uint8)
pair = np.array([[sum(((a >> i)&1)*((b >> (i^1))&1) for i in range(n)) % 2
                  for b in range(64)] for a in range(64)], dtype=np.uint8)

def pack(cols):
    return np.bitwise_or.reduce(cols.astype(np.uint64) << sh, axis=-1)

def cols(key):
    return [(int(key) >> (6*i)) & 63 for i in range(6)]

def vector_perm(key):
    p = [0]
    for v in cols(key):
        p += [a ^ v for a in p]
    return p

def matrix(key):
    return np.array([[(v >> i)&1 for v in cols(key)] for i in range(6)], np.uint8)

# Enumerate Sp_6(2) once by all ordered symplectic bases.
batches = []
for first in range(1,64):
    x = np.array([[first]], np.uint8)
    for i in range(1,n):
        ok = np.broadcast_to(V != 0, (len(x),64)).copy()
        for j in range(i):
            ok &= (pair[x[:,j]] == (j == (i^1)))
        row, v = np.nonzero(ok)
        x = np.column_stack((x[row], v.astype(np.uint8)))
    batches.append(pack(x))
keys = np.sort(np.concatenate(batches))
del batches
assert len(keys) == N and np.all(keys[1:] != keys[:-1])

rng = Random(6336)
for attempt in range(100):
    genkeys = [keys[rng.randrange(N)] for _ in range(2)]
    perms = [vector_perm(k) for k in genkeys]
    if PermutationGroup([Permutation(p) for p in perms]).order() == N:
        break
else:
    raise RuntimeError("no generating pair")

# Connected components under simultaneous binary matrix conjugation.
neighbors = []
for p in perms:
    inv = np.argsort(p)
    out = np.zeros(N,np.uint64)
    for j in range(n):
        mask = sum(1 << (6*i) for i in range(n) if (int(inv[1<<i]) >> j)&1)
        lookup = np.array(p,np.uint64)*np.uint64(mask)
        out ^= lookup[(keys >> (6*j)) & 63]
    idx = np.searchsorted(keys,out)
    assert np.array_equal(keys[idx],out)
    neighbors.append(idx.astype(np.int32))
edges = np.stack(neighbors,axis=1).ravel()
graph = csr_matrix((np.ones(len(edges),np.uint8), edges, np.arange(0,2*N+1,2,np.int32)),
                   shape=(N,N))
nc, label = connected_components(graph,directed=True,connection="strong")
del graph, edges, neighbors, idx, out
labs, firsts, sizes = np.unique(label, return_index=True, return_counts=True)
assert np.array_equal(labs,np.arange(nc))

# GF(4) = GF(2)[w]/(w^2+w+1), w encoded as 2.
mul = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], np.uint8)
bar = np.array([0,1,3,2],np.uint8)
def mm(a,b):
    a0,a1,b0,b1 = a&1,a>>1,b&1,b>>1
    lo = a0@b0
    return ((lo^(a1@b1))&1) | (((((a0^a1)@(b0^b1))^lo)&1)<<1)

def normalize(a):
    flat = a.reshape(len(a),-1)
    pivot = flat[np.arange(len(a)),np.argmax(flat!=0,axis=1)]
    assert np.all(pivot)
    return mul[bar[pivot,None,None],a]

ii,jj = np.triu_indices(6,1)
def formkeys(a):
    return np.bitwise_or.reduce(a[:,ii,jj].astype(np.uint32) <<
                                (2*np.arange(15,dtype=np.uint32)),axis=1)

gens = [matrix(k) for k in genkeys]
v = np.array([1,0,2,0,0,0],np.uint8)
gens.append(I ^ mul[v[:,None],bar[v[sw]][None,:]])  # isotropic transvection
assert all(np.array_equal(mm(bar[g.T],mm(J,g)),J) for g in gens)

# A projective form [t^T J t] has stabilizer Z Sp in SU: a unitary
# matrix preserving J also as a bilinear form is binary after rescaling.
F, T = J[None,:,:], I[None,:,:]
allF, allT = [F], [T]
seen = set(map(int,formkeys(F)))
while len(F):
    ff, tt = [], []
    for g in gens:
        f = normalize(mm(g.T,mm(F,g)))
        keep = []
        for i,k in enumerate(formkeys(f)):
            if int(k) not in seen:
                seen.add(int(k))
                keep.append(i)
        if keep:
            ff.append(f[keep])
            tt.append(mm(T[keep],g))
    if not ff:
        break
    F,T = np.concatenate(ff),np.concatenate(tt)
    allF.append(F)
    allT.append(T)
F,T = np.concatenate(allF),np.concatenate(allT)
assert len(F) == degree
assert np.array_equal(normalize(mm(T.swapaxes(1,2),mm(J,T))),F)
invT = bar[T.swapaxes(1,2)][:,sw,:][:,:,sw]
assert np.all(mm(invT,T) == I)

# Compute the restricted permutation character at every H-class. For a
# fixed coset, t h t^-1 is scalar times a binary matrix. Its H-class
# identifies an actual fusion, not merely a match of order/centralizer.
targets, fixed, orders = [], [], []
for k in keys[firsts]:
    h = matrix(k)
    eq = np.all(normalize(mm(h.T,mm(F,h))) == F,axis=(1,2))
    fixed.append(int(eq.sum()))
    y = normalize(mm(mm(T[eq],h),invT[eq]))
    assert np.all(y < 2)
    ycols = np.sum(y.astype(np.uint64) << np.arange(n,dtype=np.uint64)[None,:,None],
                   axis=1)
    codes = pack(ycols)
    idx = np.searchsorted(keys,codes)
    assert np.array_equal(keys[idx],codes)
    targets.append(tuple(sorted(set(map(int,label[idx])))))
    orders.append(int(Permutation(vector_perm(k)).order()))

signature = Counter()
for target in sorted(set(targets)):
    a = target[0]
    assert all(targets[b] == target and fixed[b] == fixed[a] and orders[b] == orders[a]
               for b in target)
    mass_H = sum(int(sizes[b]) for b in target)
    c, rem = divmod(fixed[a]*N,mass_H)
    assert rem == 0 and G%c == 0
    signature[orders[a],c] += 1
    print("order, |C_PSU|, fixed cosets, fused H representatives (packed binary columns):",
          orders[a],c,fixed[a],[int(keys[firsts[b]]) for b in target])

from_turn1 = [(1,9196830720,1),(2,36864,1),(2,147456,1),(2,13271040,1),
              (3,1944,1),(3,46656,1),(3,77760,1),(4,256,1),(4,768,1),
              (4,1536,1),(5,30,1),(6,72,2),(6,216,1),(6,288,1),(6,576,1),
              (6,1728,1),(7,7,1),(8,32,1),(9,27,1),(10,10,1),(12,24,1),
              (12,48,1),(15,15,1)]
assert signature == Counter({(o,c):m for o,c,m in from_turn1})
covered = sum(m*(G//c) for (o,c),m in signature.items())
weighted = degree*sum(Fraction(int(sz),f) for sz,f in zip(sizes,fixed))
assert weighted == covered
print("H classes, covered PSU classes, covered elements, D, delta:",
      nc,sum(signature.values()),covered,G-covered,Fraction(G-covered,G))
print("stabilizer histogram (fixed cosets -> number of H elements):",
      {f:sum(int(sz) for sz,g in zip(sizes,fixed) if f==g) for f in sorted(set(fixed))})
print("installed offline CTblLib locations:",
      [str(p) for base in {Path(sys.prefix)/"share/gap/pkg",Path("/usr/share/gap/pkg"),
                           Path("/usr/local/share/gap/pkg"),Path.cwd()}
       for p in base.glob("[cC][tT][bB][lL][lL][iI][bB]*") if p.is_dir()])
```
