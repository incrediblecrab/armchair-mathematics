```python
import itertools as it
from collections import defaultdict, Counter
from fractions import Fraction
import numpy as np

def fw(a):
    a = a.copy()
    k = 1
    while k < a.shape[-1]:
        v = a.reshape(-1, 2*k)
        l, r = v[:, :k].copy(), v[:, k:].copy()
        v[:, :k], v[:, k:] = l+r, l-r
        k *= 2
    return a

W4 = fw((1-2*((np.arange(65536)[:,None]>>np.arange(16))&1)).astype(np.int8))
G4 = defaultdict(list)
for h in np.flatnonzero(W4[:,15]==0):
    G4[tuple(W4[h,[7,11,13,14]])].append(int(h))
A, B = [], []
for grp in G4.values():
    A.append(np.repeat(grp,len(grp)))
    B.append(np.tile(grp,len(grp)))
A, B = np.concatenate(A), np.concatenate(B)
masks = A + (B<<16)
W5 = np.column_stack((W4[A]+W4[B], W4[A]-W4[B]))
top = [s for s in range(32) if s.bit_count()==3]
# All cubic coefficients are multiples of 1/4. Pack the signed numerators.
assert not np.any(W5[:,top]%8)
key = ((W5[:,top]//8+4).astype(np.int64) @ (9**np.arange(10)))
order = np.argsort(key)
keys, starts, counts = np.unique(key[order],return_index=True,return_counts=True)
ranges = {int(k):order[a:a+c] for k,a,c in zip(keys,starts,counts)}
print("Arbitrary six-input cubics:",sum(int(c)**2 for c in counts))

# Quotient the first slice by translations, permutations, and output negation.
full = 2**32-1
moves = []
for k in range(5):
    lo = sum(1<<x for x in range(32) if not (x>>k&1))
    moves.append((lo,1<<k))
for k in range(4):
    lo = sum(1<<x for x in range(32) if (x>>k)&3==1)
    moves.append((lo,1<<k))
seen = set()
reps = []
for idx, hh in enumerate(masks):
    h = int(hh)
    if h in seen:
        continue
    reps.append(idx)
    seen.update([h,h^full])
    todo = [h]
    while todo:
        t = todo.pop()
        for lo,d in moves:
            delta = (t^(t>>d))&lo
            v = t^delta^(delta<<d)
            if v not in seen:
                seen.update([v,v^full])
                todo.append(v)
assert len(seen)==len(masks)
print("Five-input slice orbits:",len(reps), "representative pairs:",
      sum(len(ranges[int(key[i])]) for i in reps))

# With at most five nonzero singleton coefficients, setting all other
# variables to constants can only increase the weighted objective for
# some restriction and preserves feasibility. The odd lift of that
# restriction has at most six variables and still has degree at most 3.
# It remains to check six active singletons on six inputs.
sing = [1,2,4,8,16,32]
profiles = Counter()
for i in reps:
    partners = ranges[int(key[i])]
    v = W5[partners]
    w = np.column_stack((W5[i]+v,W5[i]-v))
    pick = np.all(w[:,sing]!=0,axis=1)
    if not np.any(pick):
        continue
    w = w[pick]
    assert np.all(np.abs(w[:,sing])==16)
    enc = np.packbits(w!=0,axis=1,bitorder="little").copy().view(np.uint64).ravel()
    for e in np.unique(enc):
        rows = [s for s in range(64) if int(e)>>s&1]
        rows = tuple(s for s in rows if not any(t!=s and s&t==s for t in rows))
        profiles[rows] += 1

def upper(rows):
    M = [[(s>>i)&1 for i in range(6)] for s in rows]
    c = [sum(col) for col in zip(*M)]
    T = len(rows)
    for k in range(1000):
        val = sum(Fraction(T,16*t) for t in c)
        if val<1:
            return val
        row = max(M,key=lambda r:sum(Fraction(bit,t*t) for bit,t in zip(r,c)))
        c = [t+bit for t,bit in zip(c,row)]
        T += 1
    return val
certs = [upper(rows) for rows in profiles]
print("Six-active maximal-support profiles (without permutation quotient):",len(profiles))
print("Exact squared upper certificates:", Counter(certs))
print("Every certificate strictly below one:",all(x<1 for x in certs))
```
