```python
from itertools import product, combinations, combinations_with_replacement
from collections import defaultdict, Counter
from math import comb
import numpy as np

q = 16
V = list(product(range(2), repeat=3))
P = defaultdict(list)
for t in product(range(q+2), repeat=4):
    P[sum(t), (t[2]+t[3]) % q, (t[1]+t[3]) % q].append(t)
rows = []
for k in (q, 3*q):
    for (l,a,b), left in P.items():
        if (k-l) % q == 0:
            rows.extend(s+t for s in left
                        for t in P.get((k-l, -a % q, -b % q), ()))
R = np.array(rows, dtype=np.int16)
del P, rows
assert np.all((R @ np.array(V)) % q == 0)
E = R[(R % 2 == 0).all(axis=1)] // 2
print("q=16 projected q/3q selections, all/even:", len(R), len(E), flush=True)

def bits(a):
    return int.from_bytes(np.packbits(a, bitorder='little').tobytes(), 'little')

def local_masks(n):
    masks = set()
    for a,b,c in product(range(n+1), repeat=3):
        d = n-a-b-c
        if d < 0:
            continue
        m = (a,b,c,d)
        s = 0
        for x in product(*(range(v+1) for v in m)):
            k = sum(x)
            if k%2 == 0 and (x[1]+x[3])%2 == (x[2]+x[3])%2 == 0:
                s |= 1 << (k//2)
        masks.add(s)
    return [s for s in masks if not any(t!=s and t&s==t for t in masks)]

mins = [local_masks(n) for n in range(19)]
assert all(s & (1<<8) for s in mins[18])
print("minimal local even zero-tag masks at populations 0..18:", mins, flush=True)

le = [[bits(E[:,i] <= a) for a in range(9)] for i in range(8)]
eq = [[bits(E[:,i] == a) for a in range(9)] for i in range(8)]
single = [[[bits(np.array([(s >> int(k)) & 1 for k in E[:,i]], dtype=bool))
            for s in mins[n]] for n in range(18)] for i in range(8)]
U = (1 << len(E))-1
stats = Counter()
ex = {}
# Cube flips put a minimum b at 000, then coordinate permutations sort
# its three neighbors. This covers every orbit, with possible duplicates.
for a in range(9):
    for v1,v2,v4 in combinations_with_replacement(range(a,9),3):
        for v3,v5,v6 in product(range(a,9), repeat=3):
            prefix = (a,v1,v2,v3,v4,v5,v6)
            subtotal = sum(prefix)
            for d in (1,3,5,7):
                last = (95-d)//2 - subtotal
                if not a <= last <= 8:
                    continue
                b = prefix+(last,)
                stats["half-profiles checked"] += 1
                mask = U
                for i,t in enumerate(b):
                    mask &= le[i][t]
                if not mask:
                    stats["no even projection"] += 1
                    ex.setdefault("no even projection",b)
                    continue
                # One arbitrary mixed vertex; every other tag contributes
                # zero because every selected count is even.
                for i,t in enumerate(b):
                    for n in (2*t,2*t+1):
                        if any(not (mask & s) for s in single[i][n]):
                            stats["one mixed unresolved"] += 1
                            ex.setdefault("one mixed",(b,d,i,n))
                # All mixed directions parallel. At even interior sizes
                # either coefficient of that direction is available.
                vals = [(0,0)]
                for i,t in enumerate(b):
                    if t and not (mask & (le[i][t-1] ^ le[i][0])):
                        full = mask & eq[i][t]
                        if full:
                            vals += [(k+1,h^full) for k,h in vals]
                if any(k<=8-d and h==mask for k,h in vals):
                    stats["parallel unresolved"] += 1
                    ex.setdefault("parallel",(b,d))
print("one-mixed and parallel checks:", dict(stats), ex, flush=True)

# For two independent mixed anchors, require 0<x_i<n_i at both.
# Check every eligible labeled pair of populations by cube symmetry.
# First cover n already covered after rounding down to even; use the
# original unrounded capacities on every exception.
F = np.array(list(product(range(9),repeat=5)), dtype=np.int16)
fs = F.sum(axis=1)
odds = {d:list(combinations(range(8),d)) for d in (1,3,5,7)}
for j in (1,3,7):
    W = R[(R[:,0]>0)&(R[:,j]>0)].copy()
    W[:,[0,j]] += 1
    W = W[(W<=17).all(axis=1)]
    H = (W+1)//2
    H = H[(H<=8).all(axis=1)]
    T = np.full((9,)*7, 99, dtype=np.int8)
    np.minimum.at(T, tuple(H[:,:7].T), H[:,7])
    for axis in range(7):
        np.minimum.accumulate(T,axis=axis,out=T)
    masks = [[bits(W[:,i]<=a) for a in range(18)] for i in range(8)]
    tab = [[[masks[i][a]&masks[i+1][b] for b in range(18)] for a in range(18)]
           for i in (0,2,4,6)]
    total = fine = missed = 0
    examples = []
    for a in range(1,9):
        for b in range(9):
            if j==1 and not b:
                continue
            t = T[(a,b,*F.T)]
            for d in (1,3,5,7):
                last = (95-d)//2-a-b-fs
                valid = (last>=0)&(last<=8)
                if j==3:
                    valid &= F[:,1]>0
                elif j==7:
                    valid &= last>0
                total += int(valid.sum())*comb(8,d)
                ix = np.flatnonzero(valid & (t>last))
                fine += len(ix)*comb(8,d)
                for k in ix:
                    n = [2*a,2*b,*(2*F[k]).tolist(),2*int(last[k])]
                    for odd in odds[d]:
                        for i in odd:
                            n[i] += 1
                        if not (tab[0][n[0]][n[1]] & tab[1][n[2]][n[3]]
                                & tab[2][n[4]][n[5]] & tab[3][n[6]][n[7]]):
                            missed += 1
                            if len(examples)<3:
                                examples.append(n.copy())
                        for i in odd:
                            n[i] -= 1
    print("mixed anchor distance / eligible labeled populations / needed unrounded check / missed / examples:",
          j.bit_count(), total, fine, missed, examples, flush=True)
```
