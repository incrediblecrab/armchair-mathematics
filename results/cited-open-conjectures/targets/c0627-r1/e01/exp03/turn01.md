```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np

E = list(combinations(range(6), 2))
ei = {e:i for i,e in enumerate(E)}
def comps(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in comps(n-i,k-1):
                yield (i,)+tail

H = np.array(list(comps(10,6)), dtype=np.int16)
cuts = list(product(range(3), repeat=6))  # 0=outside, 1=A, 2=B
D = np.array([[int(t==1)-int(t==2) for t in c] for c in cuts], np.int16)
W = np.array([[int(c[i]==2 and c[j]!=1)+int(c[j]==2 and c[i]!=1)
               for i,j in E] for c in cuts], np.int16)
delta = H @ D.T
pH = (H%2) @ (1 << np.arange(6))
P = np.array([[(p & mask).bit_count()%2 for p in range(64)]
              for mask in range(64)], dtype=np.int16)

@lru_cache(None)
def component_data(support):
    adj = [0]*6
    for z,(i,j) in enumerate(E):
        if support>>z & 1:
            adj[i] |= 1<<j
            adj[j] |= 1<<i
    out = []
    for c in cuts:
        left = sum(1<<i for i in range(6) if c[i]==0)
        pieces = []
        while left:
            bit = left & -left
            seen, todo = bit, bit
            while todo:
                bit = todo & -todo
                todo ^= bit
                add = adj[bit.bit_length()-1] & left & ~seen
                seen |= add
                todo |= add
            left ^= seen
            cross = sum(1<<z for z,(i,j) in enumerate(E)
                        if ((seen>>i&1 and c[j]==2) or (seen>>j&1 and c[i]==2)))
            pieces.append((seen,cross))
        out.append(pieces)
    return out

@lru_cache(None)
def tau_table(support,odd):
    T = np.zeros((64,len(cuts)),dtype=np.int16)
    for k,pieces in enumerate(component_data(support)):
        for mask,cross in pieces:
            T[:,k] += P[mask] ^ ((odd & cross).bit_count()%2)
    return T

perms = [tuple(ei[tuple(sorted((p[i],p[j])))] for i,j in E)
         for p in permutations(range(6))]
def image(idx, p):
    return tuple(sorted(p[i] for i in idx))
unseen = set(combinations(range(15),10))
profiles = labeled = no_common = bad9 = 0
minimum = 3004
worst = None
exception = None
hist = Counter()
while unseen:
    full = min(unseen)
    orb = {image(full,p) for p in perms}
    unseen -= orb
    rest = sorted(set(range(15))-set(full))
    auto = [tuple(rest.index(p[i]) for i in rest) for p in perms if image(full,p)==full]
    small = set(comps(5,5))
    u = np.zeros(15,np.int16)
    u[list(full)] = 1
    slope = delta + W @ u
    while small:
        weights = min(small)
        wo = {tuple(weights[i] for i in a) for a in auto}
        small -= wo
        profiles += 1
        labeled += len(orb)*len(wo)
        m = 8*u.copy()
        m[rest] = weights
        support = sum(1<<i for i in range(15) if m[i])
        odd = sum(1<<i for i in range(15) if m[i]%2)
        deg = [sum(int(m[z]) for z,e in enumerate(E) if i in e) for i in range(6)]
        idx = np.flatnonzero(np.all(9*H <= deg,axis=1))
        T = tau_table(support,odd)
        ok = np.all(9*delta[idx]+ W@m >= T[pH[idx]],axis=1)
        stable = ok & np.all(slope[idx]>=0,axis=1)
        a,b = int(ok.sum()),int(stable.sum())
        bad9 += not a
        no_common += not b
        if not b and exception is None:
            exception = (m.tolist(),a)
        if b<minimum:
            minimum=b
            worst=(m.tolist(),a,b,H[idx[np.flatnonzero(stable)[0]]].tolist() if b else None)
        hist[b] += 1
print("edge order", E, "targets",len(H),"cuts",len(cuts))
print("10 full edges; other five share five copies: orbit reps, labeled profiles",profiles,labeled)
print("q=9 profiles without factor; profiles without single target valid at EVERY odd q>=9",bad9,no_common)
print("minimum robust target count; extremizer (m at 9, #targets at 9, #robust, sample h)",minimum,worst)
print("five lowest robust counts and orbit frequencies",sorted(hist.items())[:5],"first exception",exception)
```

