```python
from itertools import permutations, combinations
from collections import Counter
import hashlib
import numpy as np

def rot(w, k):
    k %= len(w)
    return w[k:] + w[:k]

def swap(w, a, b):
    v = list(w)
    v[a], v[b] = v[b], v[a]
    return tuple(v)

reps = [(1,) + p for p in permutations(range(2, 8))]
rid = {w:i for i,w in enumerate(reps)}
def canon7(w):
    h = w.index(1)
    return rid[rot(w, h)], h

t8 = list(combinations(range(8), 2))
unit = tuple(range(8))
moves = {swap(unit, *t) for t in t8}
moves |= {swap(swap(unit, *s), *t) for s in t8 for t in t8 if s != t}
bad0 = set()
for h in range(7):
    w = rot(reps[0], -h) + (8,)
    for d in moves:
        v = tuple(w[i] for i in d)
        j, k = canon7(rot(v, v.index(8)+1)[:-1])
        if k == h:
            bad0.add(j)
bad = np.zeros((720,720), bool)
for i,p in enumerate(reps):
    for j in bad0:
        bad[i, rid[tuple(p[x-1] for x in reps[j])]] = True
rng = np.random.Generator(np.random.PCG64(3607))
gs = rng.permutation(720).reshape(90,8)
while True:
    dirty = np.argwhere(np.triu(bad[gs[:,:,None],gs[:,None,:]],1))
    if not len(dirty):
        break
    changed = False
    for z in rng.permutation(len(dirty)):
        g,a,b = map(int,dirty[z])
        for i in (a,b):
            v = gs[g,i]
            keep = np.delete(gs[g],i)
            ok = ~bad[gs[:,:,None],keep].any(axis=2)
            nbad = bad[v,gs]
            ok &= (nbad.sum(axis=1)[:,None]-nbad==0)
            ok[g] = False
            cs = np.flatnonzero(ok)
            if len(cs):
                k,j = divmod(int(rng.choice(cs)),8)
                gs[g,i],gs[k,j] = gs[k,j],v
                changed = True
                break
        if changed:
            break
    assert changed
assert hashlib.sha256(gs.astype("<u2").tobytes()).hexdigest()=="c7b3450347ed3c875e866181b0fd2ea3e7a80de7bea2dad88e1774ac3fd4fb2d"
group = np.empty(720, dtype=int)
group[gs.ravel()] = np.repeat(np.arange(90),8)
def col(w):
    g,h = canon7(w)
    return int(7*group[g]+h)

# Drop the entire circular-lift restriction on token 8. Allow *any*
# bijection on the 630 slots for each seven-star skeleton independently.
# For w in S7 form the odd parent w,8,...,34,35,36, swapping the two
# markers if necessary. Left transpositions swap array positions.
# A neighbor is selected iff its transported color is its marker slot:
# the parity condition already holds. Thus each transposition contributes
# an indicator vector on these 5040 odd parents.
W = list(permutations(range(1,8)))
N = len(W)
ones = (1<<N)-1
def columns(order):
    out = [0]*630
    for k,w in enumerate(W):
        out[col(order(w))] |= 1<<k
    assert all(v.bit_count()==8 for v in out)
    return out

# Outside/outside swaps keep w; small/outside swaps move the i-th small
# token to the end of w. For an individual swap the new skeleton and
# unordered marker slot do not depend on w, even when it swaps a marker.
parts = [columns(lambda w:w)]
for i in range(7):
    parts.append(columns(lambda w,i=i:w[:i]+w[i+1:]+w[i:i+1]))
external = list(dict.fromkeys(v for part in parts for v in part))

# All 21 small/small swaps stay on the ROOT skeleton and physical slot.
# Their contribution is fixed once its inverse-transport color j is fixed.
L = [0]*630
for s in combinations(range(7),2):
    vs = columns(lambda w,s=s:swap(w,*s))
    for j,v in enumerate(vs):
        assert not L[j]&v
        L[j] |= v
assert all(v.bit_count()==21*8 for v in L)
assert 21+7*29+29*28//2==630

def reduce_row(v, basis, rhs=0):
    while v:
        k = v.bit_length()-1
        if k not in basis:
            break
        u,b = basis[k]
        v ^= u
        rhs ^= b
    return v,rhs

def insert(v,b,basis):
    u,c = reduce_row(v,basis,b)
    if u:
        basis[u.bit_length()-1] = (u,c)
    return bool(u) or c==0

basis = {}
for v in external:
    assert insert(v,0,basis)
assert reduce_row(ones,basis)==(0,0)
res = [reduce_row(ones^v,basis)[0] for v in L]
print("odd parents; distinct external pack columns; GF(2) rank:",
      N,len(external),len(basis))
print("root colors rejected / 630:",sum(bool(v) for v in res))
print("surviving colors:",[j for j,v in enumerate(res) if not v])
print("rejected counts by rank of label 1:",
      [sum(bool(res[j]) for j in range(h,630,7)) for h in range(7)])

# Seek a single parity functional blocking all root colors, or partition
# the rejected colors into batches with separately verified functionals.
# Serialize dual vectors as 630 bytes, little-endian bitset on lex S7.
remaining = [j for j,v in enumerate(res) if v]
certs = []
while remaining:
    eq = basis.copy()
    for j in remaining:
        insert(L[j],1,eq)
    z = 0
    for k,(u,b) in sorted(eq.items()):
        if ((z&u).bit_count()&1) != b:
            z |= 1<<k
    assert all((z&u).bit_count()%2==0 for u in external)
    assert (z&ones).bit_count()%2==0
    hit = [j for j in remaining if (z&L[j]).bit_count()%2]
    assert hit
    certs.append(z)
    print("dual odd-parent subset: weight, newly rejected colors, SHA256:",
          z.bit_count(),len(hit),hashlib.sha256(z.to_bytes(630,"little")).hexdigest())
    remaining = [j for j in remaining if j not in set(hit)]
print("verified duals:",len(certs))
if len(certs)==1:
    print("single dual, hex bytes for independent dot-product verification:")
    print(certs[0].to_bytes(630,"little").hex())
```
