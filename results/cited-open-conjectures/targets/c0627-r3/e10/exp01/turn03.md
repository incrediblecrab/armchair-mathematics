```python
from itertools import product, permutations, combinations_with_replacement
from collections import Counter, defaultdict
from math import comb
import numpy as np

# Finish the width-screen residuals with 2, 3 or 4 nonconstant fibres.
U = (1, 2, 4, 3, 5, 6, 7)
P = np.array([[(u >> i) & 1 for i in range(3)] for u in U], dtype=np.int16)
m = (3, 3, 3, 4, 4, 4, 4)
H = {n: [x for x in combinations_with_replacement(range(5), n) if sum(x)%5 == 0]
     for n in (3, 4)}
def widths(x):
    A = [{0}] + [set() for _ in x]
    for g in x:
        for i in range(len(x), 0, -1):
            A[i].update((v+g)%5 for v in A[i-1])
    return tuple(len(a)-1 for a in A)
bywidth = {n: defaultdict(list) for n in H}
scale = {}
for n, xs in H.items():
    for i, x in enumerate(xs):
        bywidth[n][widths(x)].append(i)
        for t in range(1,5):
            scale[n,i,t] = xs.index(tuple(sorted(a*t%5 for a in x)))

perms = []
for p in permutations(range(3)):
    perms.append(tuple(U.index(sum(((u >> p[i]) & 1) << i for i in range(3)))
                       for u in U))
act = lambda a,p: tuple(a[k] for k in p)
V3 = np.array(list(product(range(5), repeat=3)), dtype=np.int16)
planes = np.array([np.flatnonzero(V3 @ v % 5 == 0) for v in V3
                   if next((a for a in v if a), 0) == 1])
pats = np.array(list(product(*(range(n+1) for n in m))), dtype=np.int16)
s = pats.sum(axis=1)
ix = (s >= 6) & (s <= 12)
pats, s = pats[ix], s[ix]
keys = (s-6)*125 + ((pats @ P) % 5) @ np.array([25,5,1], dtype=np.int16)
scores = [{w:np.array(w,dtype=np.int8)[pats[:,i]] for w in bywidth[n]}
          for i,n in enumerate(m)]

V = np.array(list(product(range(5), repeat=4)), dtype=np.int16)
weights = np.array([125,25,5,1], dtype=np.int16)
sub = (((V[None,:,:] - V[:,None,:]) % 5) @ weights).astype(np.intp)
kern = np.array([np.flatnonzero(V @ v % 5 == 0) for v in V
                 if next((a for a in v if a), 0) == 1])
sites = P @ weights[:3]
def indexed(ids, means):
    B = [int(g)+(a+b)%5 for g,n,i,b in zip(sites,m,ids,means) for a in H[n][i]]
    D = np.zeros((625,13), dtype=np.int32)
    D[0,0] = 1
    for i,g in enumerate(B):
        n = min(i+1,12)
        D[:,1:n+1] += D[sub[g],:n]
    assert D[0,5] == 0 and D[:,10].sum() == comb(25,10)
    assert not (V[B].sum(axis=0)%5).any()
    for j in range(1,8):
        v = int(D[:,5+j].min())
        if v:
            return ("full",j), v
    v = int(D[kern,10].min(axis=1).max())
    if v:
        return ("kernel",), v
    return ("search",), int((D[:,6] == 0).sum())

res_tot = Counter()
reps = Counter()
hist = Counter()
mins = {}
left = []
for ws in product(*(bywidth[n].keys() for n in m)):
    splits = sum(max(w)>0 for w in ws)
    if not 2 <= splits <= 4:
        continue
    orbit = {act(ws,p) for p in perms}
    if ws != min(orbit):
        continue
    score = sum(d[w] for d,w in zip(scores,ws))
    hit = np.bincount(keys[score>=4],minlength=875).reshape(7,125)>0
    if hit.all(axis=1).any() or hit[4,planes].all(axis=1).any():
        continue
    stab = [p for p in perms if act(ws,p) == ws]
    seen = set()
    for ids in product(*(bywidth[n][w] for n,w in zip(m,ws))):
        for x,y in product(range(5),repeat=2):
            tup = ids+(x,y)
            if tup in seen:
                continue
            means = (0,0,0,x,y,(-x-y)%5,0)
            images = set()
            for t in range(1,5):
                si = tuple(scale[n,i,t] for n,i in zip(m,ids))
                sm = tuple(t*a%5 for a in means)
                for p in stab:
                    images.add(act(si,p)+(sm[p[3]],sm[p[4]]))
            assert tup in images and seen.isdisjoint(images)
            seen.update(images)
            mult = len(images)*len(orbit)
            key, v = indexed(ids, means)
            res_tot[splits] += mult
            reps[splits] += 1
            k = (splits,)+key
            hist[k] += mult
            mins[k] = min(mins.get(k,v),v)
            if key == ("search",):
                left.append((ids,x,y,mult,v))
assert res_tot == {2:21900, 3:88400, 4:64000}
print("width residuals replayed; exact DP orbit reps", sorted(reps.items()))
print("labelled hist", sorted(hist.items()))
print("least certificate minima (search: first-layer holes)", sorted(mins.items()))
print("remaining reps", len(left), "first 50 in U order, centred-shape indices", left[:50])
```
