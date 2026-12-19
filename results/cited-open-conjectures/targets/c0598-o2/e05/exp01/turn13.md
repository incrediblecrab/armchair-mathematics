```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path

# Close the sparse cases at orders 17 and 18 without using a published
# order bound or a SAT solver. Also audit the shell bound at 19 and 20.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def ext(A, m):
    n = len(A)
    return tuple(a | (((m >> i) & 1) << n) for i, a in enumerate(A)) + (m,)

def path6(A):
    def go(p, free):
        x = p[-1]
        for j in bits(A[x] & free):
            if len(p) == 5:
                return p + (j,)
            t = go(p + (j,), free & ~A[x])
            if t:
                return t
    for i in range(len(A)):
        t = go((i,), ((1 << len(A)) - 1) ^ (1 << i))
        if t:
            return t

C = tuple((1 << ((i-1) % 6)) | (1 << ((i+1) % 6)) for i in range(6))
valid = [m for m in range(1, 64) if m.bit_count() <= 4 and not path6(ext(C,m))]
assert min(map(int.bit_count, valid)) == 2

# q vertices touch the hexagon; z are outside its closed neighborhood;
# u of those z lie in nonsingleton components. Turn 9's exact catalog
# showed those components are cliques for Delta<=4. A clique vertex
# needs an attachment distinguishing it from another clique vertex.
# A partial attachment uses one clique neighbor and >=3 cycle neighbors,
# so these u attachments are all distinct. Singletons need degree >=2.
shell = {}
for n in range(17,21):
    shell[n] = [(q,z,u) for q in range(n-5) for z in [n-6-q] for u in range(z+1)
                if 2*q+u <= 12 and 2*q+u+2*z-u <= 4*q]
print("Feasible (cycle-neighbor count, exterior count, nonsingleton exterior count):",shell)
assert shell == {17:[(6,5,0)],18:[(6,6,0)],19:[],20:[]}

# All 12 available cycle incidences are used, so each cycle vertex has
# exactly two shell neighbors, and all six shell masks have weight two.
valid2 = [m for m in valid if m.bit_count() == 2]
active = {m for m in valid2 if not path6(ext(ext(C,m),1 << 6))}
rows = [p for p in combinations_with_replacement(valid2,6)
        if all(sum((m >> j) & 1 for m in p) == 2 for j in range(6))]
print("Weight-two masks:",valid2,"can meet an exterior singleton:",sorted(active))
for n in (17,18):
    z = n-12
    # Each active shell vertex has capacity two; each singleton needs two.
    eligible = [p for p in rows if sum(m in active for m in p) >= z]
    print("Order",n,"cycle-balanced multisets",len(rows),"sufficient active slots",eligible)
    assert eligible == [(9,9,18,18,36,36)]

# A private exterior neighbor of x yields an induced P6 whenever x,y
# have different opposite-pair masks and xy is missing. Compute the
# obstruction from the exact seven non-cycle incidences of this motif.
p = (9,9,18,18,36,36)
for a,b in combinations(sorted(set(p)),2):
    H = ext(ext(ext(C,a),b),1<<6)
    w = path6(H)
    assert w and {6,7,8} <= set(w)
    print("Forced-edge motif, masks",a,b,"P6 when xy absent:",w)

# Enumerate labeled shell vertices and unlabeled exterior singletons.
# No two exterior neighborhoods may be equal or comparable: this would
# fold one exterior vertex onto another. No degree lower bound or game
# restriction on the shell vertices is needed to eliminate these cases.
def enumerate_shell(z):
    ms = [m for m in range(1,64) if 2 <= m.bit_count() <= 4]
    stats = Counter()
    histogram = Counter()
    def gen(masks, first, col):
        if len(masks) == z:
            stats["incidence systems"] += 1
            X = [sum(1<<j for j,m in enumerate(masks) if m>>i&1) for i in range(6)]
            need = [sum(1 for j in range(6) if p[i] != p[j] and X[i] != X[j])
                    for i in range(6)]
            required_degree = max(2 + col[i] + need[i] for i in range(6))
            histogram[required_degree] += 1
            if required_degree <= 4:
                stats["survive mandatory shell edges"] += 1
            return
        if sum(2-c for c in col) < 2*(z-len(masks)):
            return
        for j in range(first,len(ms)):
            m = ms[j]
            if any(not (m & ~a) or not (a & ~m) for a in masks):
                continue
            if any(col[i] == 2 for i in bits(m)):
                continue
            gen(masks+(m,),j+1,tuple(c+((m>>i)&1) for i,c in enumerate(col)))
    gen((),0,(0,)*6)
    print("Order",12+z,dict(stats),"maximum forced degree histogram",dict(sorted(histogram.items())))
    assert stats["incidence systems"] and not stats["survive mandatory shell edges"]
for z in (5,6):
    enumerate_shell(z)

# Check whether the classification article itself is available locally;
# absence is not evidence for the scope of its theorem.
print("Local classification documents:", sorted(str(f) for f in Path(".").rglob("*")
      if f.is_file() and any(s in f.name.lower() for s in
      ("turcotte","yvon","4-cop","four-cop","robertson",".pdf",".bib"))))
```
