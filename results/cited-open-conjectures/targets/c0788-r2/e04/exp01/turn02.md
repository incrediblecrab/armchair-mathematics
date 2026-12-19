```python
import os
import itertools as it
import numpy as np
from collections import Counter

folder = "/tmp/harborth10_y7w4k_iu"
with np.load(os.path.join(folder, "profiles.npz")) as f:
    h, score = f["h"].astype(np.int16), f["s"]
order = np.argsort(score, kind="stable")
H, S = h[order], score[order]
m = len(H)
allbits = (1 << m) - 1
perms = [tuple((a*j+b) % 5 for j in range(5))
         for a in range(1,5) for b in range(5)]

def bits(test):
    return int.from_bytes(np.packbits(test, bitorder="little").tobytes(), "little")

def le_table(a, limit):
    return [bits(a <= v) for v in range(limit+1)]

def prefixes(a):
    return np.cumsum(np.sort(a, axis=1)[:, ::-1], axis=1)

# In one shared residue block, a d-capacitated matrix with source margins
# r and target margins c exists iff totals agree and, for every k, the k
# largest c sum to at most sum_i min(r_i, d*k). These are the integral
# bipartite-flow cut inequalities. The final k follows from equal totals.
p1 = prefixes(H)
one = [le_table(p1[:,k-1],21) for k in range(1,10)]
two = [[le_table(prefixes(H[:,5*z:5*z+5])[:,k-1],21)
        for k in range(1,5)] for z in range(2)]
parity = H[:,:5].sum(axis=1)
mass = {e: bits(parity == e) for e in range(11,22)}

tot = H[:,:5] + H[:,5:]
mx = np.maximum(H[:,:5], H[:,5:])
five = [{(v,c): bits((tot[:,j] == v) & (mx[:,j] <= c))
         for v in range(21) for c in range((v+1)//2, min(v,10)+1)}
        for j in range(5)]

def compatible(row):
    b1 = allbits
    for k, table in enumerate(one, 1):
        b1 &= table[int(np.minimum(row,k).sum())]
    b2 = mass[int(row[:5].sum())]
    for z in range(2):
        r = row[5*z:5*z+5]
        for k,table in enumerate(two[z],1):
            b2 &= table[int(np.minimum(r,2*k).sum())]
    # Matching the common C5 coordinate may use any affine relabeling.
    # Within each 2x2 block only the larger target margin matters.
    t = row[:5]+row[5:]
    cap = np.minimum(row[:5],5)+np.minimum(row[5:],5)
    keys = list(zip(t.tolist(),cap.tolist()))
    b5 = 0
    for p in perms:
        b = five[0][keys[p[0]]]
        for j in range(1,5):
            if not b:
                break
            b &= five[j][keys[p[j]]]
        b5 |= b
    return b1,b2,b5

INF = 10**8
def least(b, start):
    v = b >> start
    return int(S[start+(v & -v).bit_length()-1]) if v else INF

# Visiting a direction of minimum score loses no sets, including ties.
# Also compute the bound without this assumption for comparison.
idx = np.flatnonzero(score <= 0)
mins = np.empty((len(idx),3), dtype=np.int64)
unrestricted = np.empty_like(mins)
for j,i in enumerate(idx):
    bs = compatible(h[i])
    start = int(np.searchsorted(S,score[i]))
    for k,b in enumerate(bs):
        mins[j,k] = least(b,start)
        unrestricted[j,k] = least(b,0)
mult = np.array([10,5,2])
bound = score[idx] + mins @ mult
weakbound = score[idx] + unrestricted @ mult
assert np.all(bound >= weakbound)
keep = bound <= 0
np.savez_compressed(os.path.join(folder,"sieve.npz"),idx=idx,mins=mins,
                    bound=bound,weakbound=weakbound,keep=idx[keep])

# Independently verify the flow minima give genuine lower bounds on the
# 17 actual partners in a concrete set (including all three gcd types).
import math
A = [(x,y) for y in (0,1) for x in range(10)]+[(0,2)]
directions = sorted({min((u*a%10,u*b%10) for u in (1,3,7,9))
                     for a,b in it.product(range(10),repeat=2)
                     if math.gcd(a,b,10)==1})
locations = []
for a,b in directions:
    raw = Counter((a*x+b*y)%10 for x,y in A)
    q = [[raw[(5*z+6*j)%10] for j in range(5)] for z in range(2)]
    if sum(q[0]) < sum(q[1]):
        q.reverse()
    rep = max(tuple(part[j] for part in q for j in p) for p in perms)
    loc, = np.flatnonzero((H == rep).all(axis=1))
    locations.append(int(loc))
for j,(a,b) in enumerate(directions):
    bs = dict(zip((1,2,5),compatible(H[locations[j]])))
    for k,(c,d) in enumerate(directions):
        if j != k:
            assert bs[math.gcd(a*d-b*c,10)] >> locations[k] & 1
j = int(np.argmin(S[locations]))
i = int(np.flatnonzero(idx == order[locations[j]])[0])
assert bound[i] <= 8100

print("minima direction multiplicities:", mult.tolist())
print("nonpositive profiles:", len(idx))
print("eliminated without/with minimum-direction constraint:",
      int((weakbound>0).sum()), int((bound>0).sum()))
print("survivors:", int(keep.sum()), "zero bounds:", int((bound==0).sum()))
print("survivors by maximum row:", sorted(Counter(h[idx[keep]].max(axis=1).tolist()).items()))
print("bound range:",int(bound.min()),int(bound.max()))
if keep.any():
    j = int(bound.argmin())
    print("worst: CRT profile, score, compatible minima (1,2,5), bound:",
          h[idx[j]].tolist(),int(score[idx[j]]),mins[j].tolist(),int(bound[j]))
```
