```python
from itertools import permutations
from math import comb
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix

N = 1 << 16
X = np.arange(N, dtype=np.int32)
cells = [(i,j) for i in (1,2,3) for j in (1,2,3) if i != j]

def orbit(h):
    out = set()
    for p in permutations((1,2,3)):
        for t in (False, True):
            v = 0
            for k,(i,j) in enumerate(cells):
                if (h >> k) & 1:
                    u,w = p[i-1],p[j-1]
                    v |= 1 << cells.index((w,u) if t else (u,w))
            out.add(v)
    return out

reps = [h for h in range(64) if min(orbit(h)) == h]
assert len(reps) == 13 and sum(len(orbit(h)) for h in reps) == 64

# Keep one traversal per unoriented simple cycle.
cycles = {}
for k in (2,3,4):
    for L in permutations(range(4), k):
        for R in permutations(range(4), k):
            edges = tuple(e for i in range(k) for e in
                          (4*L[i]+R[i], 4*L[(i+1)%k]+R[i]))
            cycles[sum(1 << e for e in edges)] = edges
assert Counter(map(len,cycles.values())) == {4:36, 6:96, 8:72}

# Gain-independent component edge sets and graphic ranks.
parts = np.zeros((N,8), dtype=np.int32)
graphic = np.empty(N, dtype=np.int8)
for x in range(N):
    parent = list(range(8))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    y,edges = x,[]
    while y:
        bit = y & -y
        e = bit.bit_length()-1
        i,j = e//4,4+e%4
        parent[root(i)] = root(j)
        edges.append((i,bit))
        y ^= bit
    graphic[x] = 8 - sum(parent[i] == i for i in range(8))
    for i,bit in edges:
        parts[x,root(i)] |= bit

def rank_table(h,m):
    labels = [None]*16
    for i in (1,2,3):
        labels[5*i] = 0       # a: t -> -t
    for k,(i,j) in enumerate(cells):
        if h & (1 << k):
            labels[4*i+j] = 1  # b: t -> 1-t
    bad = np.zeros(N, dtype=bool)
    balanced = set()
    for mask,edges in cycles.items():
        v,s = 0,1
        for e in edges:
            if labels[e] is not None:
                v,s = v+s*labels[e],-s
        if s == 1 and v % m == 0:
            balanced.add(mask)
        else:
            bad[mask] = True
    # Upward closure: a component is unbalanced iff it contains a bad cycle.
    for i in range(16):
        q = bad.reshape(-1,2,1 << i)
        q[:,1,:] |= q[:,0,:]
    rank = (graphic + bad[parts].sum(axis=1)).astype(np.int8)
    assert rank[0] == 0 and rank[-1] == 8
    return rank,balanced

def polynomial(rank):
    flat = np.ones(N,dtype=bool)
    for i in range(16):
        b = 1 << i
        flat &= ((X & b) != 0) | (rank[X | b] > rank)
    levels = [X[flat & (rank == r)] for r in range(9)]
    assert list(levels[0]) == [0] and list(levels[8]) == [N-1]

    # Flag counts and, separately, augmented flat recursion (Prop. 4.6).
    flags = [np.ones((1,1), dtype=np.int64)]
    aug = [np.ones((1,1), dtype=np.int64)]
    for r in range(1,9):
        upper = levels[r]
        f = np.zeros((len(upper),1 << (r-1)), dtype=np.int64)
        f[:,0] = 1
        a = np.zeros((len(upper),r+1), dtype=np.int64)
        for s,lower in enumerate(levels[:r]):
            d = r-s
            for j in range(0,len(upper),256):
                sl = slice(j,j+256)
                I = csr_matrix((upper[sl,None] & lower) == lower)
                if s:
                    f[sl,1 << (s-1):1 << s] = I @ flags[s]
                v = (I @ aug[s]) * (-1 if d%2 == 0 else 1)
                for k in range(d+1):
                    a[sl,k:k+s+1] += v
        flags.append(f)
        aug.append(a)

    beta = list(map(int,flags[8][0]))
    for i in range(7):
        for t in range(128):
            if t & (1 << i):
                beta[t] -= beta[t ^ (1 << i)]
    assert min(beta) >= 0
    g = [0]*4
    for t in range(64):
        if not (t & (t << 1)):
            g[t.bit_count()] += beta[127 ^ t]

    H = [0]*9
    for i,c in enumerate(g):
        for j in range(8-2*i):
            H[i+j] += c*comb(7-2*i,j)
    rec = [0]*9
    for s,A in enumerate(aug):
        d = 8-s
        for j,c in enumerate(A.sum(axis=0)):
            rec[d+j] += (-1)**d * int(c)  # Prop. 4.7
    assert H == rec
    assert g[0] == sum((-1)**int(x).bit_count() for x in X[rank == 8])
    return tuple(g),tuple(H[:8]),tuple(map(len,levels))

def disc(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

rows,cache = {},{}
for h in reps:
    recent = []
    for m in (2,3,4):
        rank,bal = rank_table(h,m)
        key = rank.tobytes()
        if key not in cache:
            cache[key] = polynomial(rank)
        g,H,lev = cache[key]
        rows[h,m] = g
        recent.append((rank,bal))
        print("mask,m,g,disc:",h,m,g,disc(g),flush=True)
        if disc(g) <= 0 or min(g) <= 0:
            print("inspect H and level counts:",H,lev,flush=True)
    if h == 63:
        for i,j in ((0,1),(1,2)):
            r,B = recent[i]
            q,C = recent[j]
            print("full mask transition",i+2,j+2,
                  "cycles lost/gained by length",
                  dict(Counter(x.bit_count() for x in B-C)),
                  dict(Counter(x.bit_count() for x in C-B)),
                  "subset ranks fell/rose",int((q<r).sum()),int((q>r).sum()))
print("distinct labeled rank tables / polynomials:",len(cache),len(set(rows.values())))
print("min discriminant:",min((disc(g),k,g) for k,g in rows.items()))
print("min normalized discriminant:",
      min((Fraction(disc(g),(g[1]*g[2])**2),k) for k,g in rows.items()))
for p,q in [(-2,1),(-1,1),(-1,2),(-1,4),(-1,8),(-1,10),(-1,16),(-1,32),(0,1)]:
    vals = [(sum(c*p**i*q**(3-i) for i,c in enumerate(g)),k) for k,g in rows.items()]
    print("q^3 G(p/q) range:",(p,q),min(vals),max(vals))
```
