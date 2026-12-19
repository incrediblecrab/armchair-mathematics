```python
from itertools import combinations
from collections import Counter
from math import comb

def path_index(n):
    p = (0, 6, 1, 5, 2, 4, 3)
    copies = [(q, t) for q in combinations(range(n), 7)
              for t in (p, tuple(6-i for i in p))]
    masks = {(i,j): bytearray((len(copies)+7)//8)
             for i,j in combinations(range(n), 2)}
    for k, (q,t) in enumerate(copies):
        for a,b in zip(t,t[1:]):
            masks[tuple(sorted((q[a],q[b])))][k//8] |= 1 << (k%8)
    return (1 << len(copies))-1, {e:int.from_bytes(m,'little') for e,m in masks.items()}

indices = {n:path_index(n) for n in (13,14)}

def forced_red_path(order, blue_allowed):
    full, masks = indices[len(order)]
    pos = {z:i for i,z in enumerate(order)}
    remaining = full
    for a,b in blue_allowed:
        remaining &= ~masks[tuple(sorted((pos[a],pos[b])))]
        if not remaining:
            return False
    return True

dyck = []
for positions in combinations(range(1,13),6):
    S = set(positions)
    if all(2*sum(i <= k for i in S) >= k for k in range(1,13)):
        dyck.append(S)
assert len(dyck) == 132

survivors = []
by_cut = Counter()
gap_hist = Counter()
side_hist = Counter()
no_gap = []
for S in dyck:
    T = set(range(1,13))-S
    core = [(0,i) for i in range(1,13)] + [(s,t) for s in S for t in T if s<t]
    for cut in range(13):
        order = list(range(cut,13)) + list(range(cut))
        if forced_red_path(order,core):
            continue
        by_cut[cut] += 1
        word = ''.join('S' if i in S else 'T' for i in range(1,13))
        survivors.append((word,cut))
        options = []
        for g in range(14):
            ext = order[:g]+[13]+order[g:]
            v = ext.index(0)
            cyclic = ext[v+1:]+ext[:v]
            x = cyclic.index(13)
            for side, allowed in enumerate((cyclic[:x],cyclic[x+1:])):
                # Neighbors of x in N(v) cannot straddle x: their two
                # spokes to v would close a blue cyclically ordered C4.
                if not S.intersection(allowed) or not T.intersection(allowed):
                    continue
                if not forced_red_path(ext, core+[(13,i) for i in allowed]):
                    options.append((g,side))
        gap_hist[len(set(g for g,d in options))] += 1
        side_hist[len(options)] += 1
        if not options:
            no_gap.append((word,cut))

print("Dyck words, cuts, total, forced-red excluded, survivors:",
      len(dyck),13,132*13,132*13-len(survivors),len(survivors))
print("survivors by cut:", [by_cut[i] for i in range(13)])
print("distinct surviving words:",len(set(w for w,c in survivors)))
print("single-nonneighbor feasible-gap histogram:",sorted(gap_hist.items()))
print("single-nonneighbor feasible-(gap,side) histogram:",sorted(side_hist.items()))
print("skeletons excluded by absence of a usable gap:",len(no_gap))
```
