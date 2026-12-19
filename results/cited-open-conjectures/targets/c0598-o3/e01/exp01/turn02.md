```python
from itertools import combinations
from functools import reduce
from operator import or_
from collections import Counter
import numpy as np

threshold = {m:13 for m in
    "073 077 111 115 151 155 313 330 331 333 335 337 353 357 370 371 373 375 377 511 515 551 555 700 703 707 713 717 730 731 733 735 737 753 757 770 771 773 775 777".split()}
for t, group in [(7,"633 636 673 677"), (8,"637"), (9,"336 376 616 656 736 776")]:
    threshold.update(dict.fromkeys(group.split(),t))

def key(P):
    used = reduce(or_, P, 0)
    return tuple(sorted(sum(1 << j for j,A in enumerate(P) if (A >> i) & 1)
                        for i in range(used.bit_length()) if (used >> i) & 1))

def verify(n):
    masks = sorted(m for m,t in threshold.items() if n < t)
    full = np.uint64((1 << len(masks))-1)
    allow = {(d,t):np.uint64(sum(1 << j for j,m in enumerate(masks)
                                if (int(m[d-1]) >> t) & 1))
             for d in (1,2,3) for t in (0,1,2)}
    # Under ground-label permutations the multiset of incidence columns
    # completely determines an orbit of ordered pairs-of-labels vertices.
    reps = [()]
    for size in range(4):
        seen = {}
        for P in reps:
            u = reduce(or_,P,0).bit_length()
            for a,b in combinations(range(min(n,u+2)),2):
                if b == u+1 and a != u:
                    continue
                Q = P + ((1 << a) | (1 << b),)
                seen.setdefault(key(Q),Q)
        reps = list(seen.values())
    ids = {key(P):i for i,P in enumerate(reps)}
    trans = {}
    for h in range(4):
        per_t = [[],[]]
        for P in reps:
            u = reduce(or_,P).bit_length()
            dst = [set(),set()]
            for a,b in combinations(range(min(n,u+2)),2):
                B = (1 << a) | (1 << b)
                t = (P[h] & B).bit_count()
                if t < 2:
                    dst[t].add(ids[key(P[:h]+(B,)+P[h+1:])])
            for t in (0,1):
                assert dst[t]
                per_t[t].append(sorted(dst[t]))
        for t,rows in enumerate(per_t):
            offsets = np.cumsum([0]+[len(r) for r in rows[:-1]])
            trans[h,t] = (np.array([j for row in rows for j in row]), offsets)

    # Coordinates are (L0-Lr,L1-Lr,L2-Lr) modulo 6; each uint64
    # evaluates all surviving mask triples independently, one bit per graph.
    x,y,z = np.indices((6,6,6))
    coords = (x,y,z)
    coll = np.zeros((len(reps),6,6,6),dtype=bool)
    prefix = {}
    for i,P in enumerate(reps):
        prefix.setdefault(key(P[:3]),[]).append(i)
        for h in range(3):
            if P[h] == P[3]:
                coll[i] |= coords[h] == 0
    seed = np.where(coll, full, np.uint64(0))

    def some(X,h):
        out = X.copy()  # pass
        axes = (h+1,) if h < 3 else (1,2,3)
        for t in (0,1,2):
            if t == 2:
                Y = X
            else:
                indices,off = trans[h,t]
                Y = np.bitwise_or.reduceat(X[indices],off,axis=0)
            if t == 0:
                out |= Y  # within a layer, only disjoint pairs are adjacent
            for d in (1,2,3):
                active = allow[d,t]
                if not active:
                    continue
                both = np.roll(Y,(d,)*len(axes),axis=axes)
                if d != 3:
                    both |= np.roll(Y,(-d,)*len(axes),axis=axes)
                out |= both & active
        return out

    def initial(W):
        # For a fixed label-prefix orbit and layer differences y,z of
        # cops 1,2 relative to cop 0, quantify over every robber start.
        wins = np.uint64(0)
        for rows in prefix.values():
            by_layer = np.bitwise_and.reduce(W[rows],axis=0)
            starts = by_layer[x,(x+y)%6,(x+z)%6]
            wins |= np.bitwise_or.reduce(np.bitwise_and.reduce(starts,axis=0).ravel())
        return int(wins)

    W = seed.copy()
    opt, universal = {}, {}
    rounds = 0
    while True:
        rounds += 1
        R = seed | (full ^ some(full ^ W,3))
        last = seed | some(R,2)
        middle = seed | some(last,1)
        Wnew = seed | some(middle,0)
        assert not np.any(W & ~Wnew)
        start = initial(Wnew)
        every = int(np.bitwise_and.reduce(Wnew.ravel()))
        for j,m in enumerate(masks):
            if start >> j & 1:
                opt.setdefault(m,rounds)
            if every >> j & 1:
                universal.setdefault(m,rounds)
        if np.array_equal(W,Wnew):
            break
        W = Wnew
    lost = [m for m in masks if m not in opt]
    print("n",n,"P6-free",len(masks),"label orbits",len(reps),
          "optimal placement capture turns",sorted(Counter(opt.values()).items()),
          "arbitrary position capture turns",sorted(Counter(universal.values()).items()),
          "robber wins from initialization",lost,flush=True)
    if opt:
        print("  slowest optimal:",max(opt.values()),
              " ".join(m for m in masks if opt.get(m)==max(opt.values())),flush=True)
    return lost

hits = [(n,m) for n in range(6,13) for m in verify(n)]
print("Candidate parameters:",hits)
```
