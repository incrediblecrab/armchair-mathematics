```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

def bits(x):
    return tuple((x >> j) & 1 for j in (2,1,0))

cube = np.array([bits(x) for x in range(8)], dtype=np.int16)
U = [(a,) + tuple(x for x in s if x != a)
     for s in combinations(range(8),6) for a in s]
W = list(combinations(range(8),6))
ui, wi = {s:i for i,s in enumerate(U)}, {s:i for i,s in enumerate(W)}
maps = []
for pi in permutations(range(3)):
    for flip in range(8):
        f = [sum(bits(x)[pi[j]] << (2-j) for j in range(3)) ^ flip for x in range(8)]
        maps.append(([ui[(f[s[0]],)+tuple(sorted(f[x] for x in s[1:]))] for s in U],
                     [wi[tuple(sorted(f[x] for x in s))] for s in W]))

# Each slice-1 fiber supplies two disjoint identical three-term packets.
# Each packet's fifth-coordinate sum is divisible by 3 (height step 3 or 6).
# This works even for an unsplit fiber; check every cap allocation.
for m in (7,8):
    for u in range(m+1):
        assert any(2*e <= u and 2*(3-e) <= m-u for e in range(4))

# In slice 0 keep one homogeneous packet at the cap-7 vertex. Every cap-8
# fiber supplies two homogeneous packets, possibly of distinct heights mod 3.
for u in range(9):
    assert u//3 + (8-u)//3 == 2

L = np.array(list(product(range(2), *([range(3)]*5))), dtype=np.int16)
R = np.array(list(product(range(3), repeat=6)), dtype=np.int16)
Ls, Rs = L.sum(1), R.sum(1)
LR, RR = [L @ cube[list(s)] % 3 for s in U], [R @ cube[list(s)] % 3 for s in W]
H = np.array(list(product(range(3), repeat=7)), dtype=np.int16).T

def free_rows(V):
    B = np.column_stack((np.ones(12,dtype=np.int16),V)).T.copy() % 3
    r, piv = 0, []
    for c in range(12):
        k = next((k for k in range(r,5) if B[k,c]), None)
        if k is None:
            continue
        B[[r,k]] = B[[k,r]]
        B[r] = B[r]*int(B[r,c]) % 3
        for k in range(r+1,5):
            B[k] = (B[k]-B[k,c]*B[r]) % 3
        piv.append(c)
        r += 1
    assert r == 5
    return [c for c in range(12) if c not in piv]

# At a cap-8 vertex with unequal packet heights, write them as a-1,a+1
# in F3. Taking both contributes 2a. Taking exactly one allows ±1 around
# the central prediction. Two or more independent ±1 choices cover F3.
seen, hist, by_mask_size = set(), Counter(), Counter()
example = None
orbits = direct = 0
for i,u in enumerate(U):
    for j,w in enumerate(W):
        if (i,j) in seen:
            continue
        orbit = {(f[i],g[j]) for f,g in maps}
        seen.update(orbit)
        orbits += 1
        V = np.column_stack((np.repeat([0,1],6),cube[list(u+w)])).astype(np.int16)
        J = free_rows(V)
        chunks = []
        for n in (9,12):
            a,b = np.flatnonzero(Ls==18-n),np.flatnonzero(Rs==n)
            x,y = np.nonzero(np.all((LR[i][a,None,:]+RR[j][None,b,:])%3==0,axis=2))
            chunks.append(np.column_stack((L[a[x]],R[b[y]])))
        P = np.vstack(chunks)
        assert np.all(P.sum(1)==18) and np.all(P @ V % 3 == 0)
        center = P[:,J] @ H % 3
        for mask in range(32):
            idx = [1+k for k in range(5) if mask>>k & 1]
            ns = (P[:,idx]==1).sum(1)
            if np.any(ns>=2):
                direct += len(orbit)
                fails = 0
            else:
                ok = np.any(np.where(ns[:,None]==0,center==0,center!=0),axis=0)
                fails = int((~ok).sum())
                if fails and example is None:
                    h = np.zeros(12,dtype=np.int16)
                    h[J] = H[:,np.flatnonzero(~ok)[0]]
                    example = (u,w,idx,h.tolist(),len(P))
            hist[fails] += len(orbit)
            by_mask_size[len(idx)] += len(orbit)*fails

assert len(seen)==168*28 and sum(hist.values())==168*28*32
print("mixed-packet search (also allows zero caps on either height):")
print("geometry orbits, labeled geometries, labeled geometry/masks, normalized cases:",
      orbits,len(seen),sum(hist.values()),sum(hist.values())*3**7)
print("geometry/masks discharged by one profile for every center:",direct)
print("#failing centers -> #labeled geometry/masks:",sorted(hist.items()))
print("total failing normalized cases:",sum(f*n for f,n in hist.items()))
print("failures by mask size:",sorted(by_mask_size.items()))
print("first uncovered (u,w,unequal slice-0 indices,normalized centers,#profiles):",example)
```
