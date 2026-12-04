```python
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import Counter, defaultdict
from math import prod, comb
import numpy as np

# Adjacent split-fibre stratum: exactly one Boolean prefix with five terms,
# every other prefix with at most four. Classify the prefix profiles first.
U = range(8)
P = np.array([[(u >> i) & 1 for i in range(3)] for u in U], dtype=np.int16)
acts = [tuple(sum(((u >> p[i]) & 1) << i for i in range(3)) for u in U)
        for p in permutations(range(3))]
profiles = {}
for d3,d5,d6,d7 in product(range(-1,5), repeat=4):
    # Deficits d=4-m total 7. Each bit margin is 1 mod 5 and in [-1,8],
    # hence 1 or 6. Reflect each bit if necessary to normalize its margin to 1.
    d1 = 1-d3-d5-d7
    d2 = 1-d3-d6-d7
    d4 = 1-d5-d6-d7
    d0 = 7-sum((d1,d2,d3,d4,d5,d6,d7))
    d = (d0,d1,d2,d3,d4,d5,d6,d7)
    if min(d) != -1 or max(d)>4 or d.count(-1)!=1:
        continue
    m = tuple(4-a for a in d)
    orb = {tuple(m[k] for k in p) for p in acts}
    if m == min(orb):
        profiles[m] = len(orb)
print("prefix representatives, normalized coordinate-orbit sizes", profiles, flush=True)

W = np.array(list(product(range(5), repeat=3)),dtype=np.int16)
planes = np.array([np.flatnonzero(W@v%5==0) for v in W
                   if next((a for a in v if a),0)==1])
V = np.array(list(product(range(5), repeat=4)),dtype=np.int16)
wt = np.array([125,25,5,1],dtype=np.int16)
sub = (((V[None,:]-V[:,None])%5)@wt).astype(np.intp)
kern = np.array([np.flatnonzero(V@v%5==0) for v in V
                 if next((a for a in v if a),0)==1])
sites = P@wt[:3]
G = {n:defaultdict(list) for n in range(6)}
for n in G:
    for h in combinations_with_replacement(range(5),n):
        if (sum(h)%5 == 0) != (n != 5):
            continue
        L = [{0}]+[set() for _ in h]
        for a in h:
            for j in range(n,0,-1):
                L[j].update((v+a)%5 for v in L[j-1])
        G[n][tuple(len(v)-1 for v in L)].append(h)

def frame(m):
    us = [u for u,n in enumerate(m) if 0<n<5]
    for A in combinations(us,4):
        # A Boolean tetrahedron has integer determinant in [-2,2].
        dif = P[list(A[1:])]-P[A[0]]
        if int(dif[0]@np.cross(dif[1],dif[2]))%5:
            others = [u for u in us if u not in A]
            return A,others[0],others[1:]
    raise AssertionError("no affine frame")

def bounds(m):
    pat = np.array(list(product(*(range(n+1) for n in m))),dtype=np.int16)
    s = pat.sum(axis=1)
    ix = (s>=6) & (s<=12)
    pat,s = pat[ix],s[ix]
    key = (s-6)*125+((pat@P)%5)@np.array([25,5,1],dtype=np.int16)
    scores = [{w:np.array(w,dtype=np.int8)[pat[:,i]] for w in G[n]}
              for i,n in enumerate(m)]
    size = 5**len(frame(m)[2])
    hist = Counter()
    residual = []
    for ws in product(*(G[n] for n in m)):
        score = sum(d[w] for d,w in zip(scores,ws))
        hit = np.bincount(key[score>=4],minlength=875).reshape(7,125)>0
        mult = size*prod(len(G[n][w]) for n,w in zip(m,ws))
        if hit.all(axis=1).any():
            hist["full"] += mult
        elif hit[4,planes].all(axis=1).any():
            hist["kernel"] += mult
        else:
            c = sum(max(w)>0 and n!=5 for n,w in zip(m,ws))
            hist[c] += mult
            residual.append((ws,c))
    assert sum(hist.values()) == size*prod(sum(map(len,G[n].values())) for n in m)
    return hist,residual

def indexed(B):
    D = np.zeros((625,13),dtype=np.int32)
    D[0,0] = 1
    for i,g in enumerate(B):
        n = min(12,i+1)
        D[:,1:n+1] += D[sub[g],:n]
    assert D[0,5]==0 and D[:,10].sum()==comb(25,10)
    assert not (V[B].sum(axis=0)%5).any()
    full = np.flatnonzero(D[:,6:].min(axis=0)>0)
    if len(full):
        return ("full",int(full[0])+1)
    if D[kern,10].min(axis=1).max():
        return ("kernel",)
    return ("search",)

allwidth = Counter()
allexact = Counter()
left = []
for m,om in profiles.items():
    hist,residual = bounds(m)
    allwidth.update(hist)
    A,b,free = frame(m)
    print("m",m,"anchors",A,"balance",b,"free",free,
          "width census",dict(hist),"residual width tuples",len(residual),flush=True)
    loc = Counter()
    u5 = m.index(5)
    for ws,c in residual:
        if c:
            continue
        for h in G[5][ws[u5]]:
            # Scaling all heights by a nonzero scalar also scales all free means.
            orb = {tuple(sorted(t*a%5 for a in h)) for t in (1,2,3,4)}
            if h!=min(orb):
                continue
            assert len(orb)==4  # sum(h) is nonzero
            for mu in product(range(5),repeat=len(free)):
                means = [0]*8
                for u,v in zip(free,mu):
                    means[u]=v
                means[b]=(-sum(h)-sum(n*v for n,v in zip(m,means)))*pow(m[b],-1,5)%5
                B = [int(g)+a for u,(n,g) in enumerate(zip(m,sites))
                     for a in (h if u==u5 else [means[u]]*n)]
                cert = indexed(B)
                loc[cert] += 4
                if cert==("search",):
                    left.append((m,h,mu))
    assert sum(loc.values())==hist[0]
    allexact.update(loc)
    print(" constant small fibres in width residual, exact certificates",dict(loc),flush=True)
print("totals over prefix representatives (no stabilizer quotient)",dict(allwidth))
print("exact-screened totals",dict(allexact),"remaining constant-case reps",len(left),left[:12])
```
