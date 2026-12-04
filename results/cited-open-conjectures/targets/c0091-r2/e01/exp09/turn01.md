```python
from itertools import product, combinations, permutations
from collections import Counter
import numpy as np

W = [w for w in product(range(4), repeat=8)
     if all(w[i] != w[i-1] for i in range(8))]
assert len(W) == 6564
N = len(W)
A = W.index((0,1)*4)
B = W.index((2,3)*4)
C = np.array(W, dtype=np.uint8)
P, Q = np.roll(C,1,axis=1), np.roll(C,-1,axis=1)
# At an endpoint, the external colour must avoid its own colour and
# one further colour: the repeated internal neighbour, or the missing colour.
E = np.where(P == Q, P, 6-C-P-Q)
S = (4*C+E).tolist()
def mask(b):
    return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
M = [[mask((C[:,i]!=a) & (C[:,i]!=e) & (E[:,i]!=a))
      for a in range(4) for e in range(4)] for i in range(8)]
ALL = (1<<N)-1
def arcs(seam, x):
    m = ALL
    for i,j in seam:
        m &= M[j][S[x][i]]
    return m
def indices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
def invert(seam):
    return tuple(sorted((j,i) for i,j in seam))
def split(seam, states):
    m = 0
    for x in indices(states):
        m |= arcs(seam,x)
    return m

# Can a single arbitrary octagon repair the odd closure between
# alternating words on disjoint palettes? Include every external parity pattern.
bad = Counter()
for L in combinations(range(8),4):
    R = tuple(i for i in range(8) if i not in L)
    def side(ports, base):
        out = []
        for bits in product(range(2),repeat=4):
            m = ALL
            for i,b in zip(ports,bits):
                m &= M[i][4*(base+b)+(base+1-b)]
            out.append(m)
        return out
    ml,mr = side(L,0),side(R,2)
    bad[sum(not (x&y) for x in ml for y in mr)] += 1
print("Single-interior repair: histogram {failed patterns out of 256: number of port partitions}",dict(sorted(bad.items())))

# Every constant-seam ring of length five, up to applying the same
# dihedral symmetry at every octagon and reversing the ring direction.
D = [tuple((t+d*i)%8 for i in range(8)) for t in range(8) for d in (-1,1)]
def canonical(s):
    return min(h for p in D for g in
               [tuple(sorted((p[i],p[j]) for i,j in s))]
               for h in (g,invert(g)))
family = set()
for L in combinations(range(8),4):
    R = tuple(i for i in range(8) if i not in L)
    for targets in permutations(L):
        family.add(canonical(tuple(zip(R,targets))))
def canonical_word(w):
    cm = {}
    return tuple(cm.setdefault(c,len(cm)) for c in w)
starts = [A]+[i for i,w in enumerate(W) if i!=A and canonical_word(w)==w]
def closes5(seam,rev,x):
    f = split(seam,arcs(seam,x))
    b = split(rev,arcs(rev,x))
    if f.bit_count()>b.bit_count():
        f,b,seam = b,f,rev
    return any(arcs(seam,y)&b for y in indices(f))
counts = Counter()
failed = []
for s in sorted(family):
    r = invert(s)
    for k,x in enumerate(starts):
        if closes5(s,r,x):
            counts["alternating start" if not k else "other start"] += 1
            break
    else:
        failed.append(s)
print("Constant seams: 1680 raw cases;",len(family),"symmetry classes;",
      dict(counts),"zero diagonals:",failed)
```
