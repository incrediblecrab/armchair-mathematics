```python
from itertools import permutations, combinations, product
from collections import Counter
from functools import lru_cache
from math import factorial, prod, comb, perm
from pathlib import Path

print("previous projection code available:", Path("m16six_v3.py").is_file(), flush=True)
W = [(0,) + z for z in permutations((1,2,3))]
P = list(permutations(range(4)))
identity = P.index((0,1,2,3))
rowmap, maskmap = [], []
for p in P:
    r = []
    for w in W:
        u = tuple(p[i] for i in w)
        j = u.index(0)
        r.append(W.index(u[j:]+u[:j]))
    rowmap.append(r)
    maskmap.append([sum(1<<r[i] for i in range(6) if m>>i&1) for m in range(64)])
comp = [[P.index(tuple(q[p[i]] for i in range(4))) for q in P] for p in P]

# A color a specifies insertion immediately after marked LABEL a in a row.
def inserted(w,a):
    j = w.index(a)+1
    v = w[:j]+(4,)+w[j:]
    g = list(range(5))
    for x,y in zip(v,v[1:]+v[:1]):
        g[x] = y
    return tuple(g)

G = [[inserted(w,a) for a in range(4)] for w in W]
# On the same five labels the difference is nonidentity and even.
# It is admissible exactly when it is a 5-cycle, i.e. fixes no label.
ok = {(i,a,j,b):all(x!=y for x,y in zip(G[i][a],G[j][b]))
      for i,j in combinations(range(6),2) for a,b in product(range(4),repeat=2)}
assert sum(ok.values()) == 96

@lru_cache(None)
def block_counts(mask,h):
    rows = [i for i in range(6) if mask>>i&1]
    idx = {i:j for j,i in enumerate(rows)}
    assert maskmap[h][mask]==mask
    ps = [(idx[rowmap[h][i]],j) for j,i in enumerate(rows)]
    tests = [(i,j,idx[i],idx[j]) for i,j in combinations(rows,2)]
    raw = good = 0
    for v in product(range(4),repeat=len(rows)):
        if any(v[k]!=P[h][v[j]] for k,j in ps): continue
        raw += 1
        good += all(ok[i,v[ci],j,v[cj]] for i,j,ci,cj in tests)
    return raw,good

@lru_cache(None)
def fixed_colors(blocks,h):
    # The stabilizer permutes the outside vertices holding singleton rows.
    # On a cycle of l such vertices one choice determines all l decorations.
    left = set(blocks)
    raw = good = 1
    while left:
        b = left.pop()
        v,t = maskmap[h][b],h
        while v!=b:
            left.remove(v)
            v,t = maskmap[h][v],comp[t][h]
        a,c = block_counts(b,t)
        raw *= a
        good *= c
    return raw,good

# Outside vertices are identified exactly by their six-row incidence masks.
# An edge is forbidden only when BOTH its endpoints shared a previous row.
def extensions(z,i):
    v = z+(0,0)
    bit = 1<<i
    seen = set()
    for j in range(len(z)+1):
        a = v[j]
        if a in seen: continue
        seen.add(a)
        w = list(v)
        w[j] |= bit
        yield tuple(sorted(x for x in w if x))
    seen.clear()
    for j,k in combinations(range(len(v)),2):
        a,b = sorted((v[j],v[k]))
        if a&b or (a,b) in seen: continue
        seen.add((a,b))
        w = list(v)
        w[j] |= bit
        w[k] |= bit
        yield tuple(sorted(x for x in w if x))

Z={()}
for i in range(6):
    Z={w for z in Z for w in extensions(z,i)}
    print("undecorated row prefixes",i+1,len(Z),flush=True)

# Count both before and after the shared-singleton collision test. S4 does
# not act freely; apply Burnside separately in each skeleton stabilizer.
# Also count fully labeled configurations to check the unfiltered answer.
hist=Counter()
largest=Counter()
while Z:
    z=Z.pop()
    images=[tuple(sorted(f[m] for m in z)) for f in maskmap]
    stab=[h for h,u in enumerate(images) if u==z]
    Z.difference_update(images)
    orbit=24//len(stab)
    assert len(set(images))==orbit
    sm=0
    for m in z: sm^=m  # odd multiplicity means singleton
    s=sm.bit_count()
    blocks=tuple(sorted(m&sm for m in z if m&sm))
    raw,good=fixed_colors(blocks,identity)
    rawfix,goodfix=map(sum,zip(*(fixed_colors(blocks,h) for h in stab)))
    assert rawfix%len(stab)==goodfix%len(stab)==0
    outside_orbit=perm(12,len(z))//prod(factorial(k) for k in Counter(z).values())
    hist[s,"skeletons"]+=1
    hist[s,"S12-raw"]+=orbit*raw
    hist[s,"S12-good"]+=orbit*good
    hist[s,"both-raw"]+=rawfix//len(stab)
    hist[s,"both-good"]+=goodfix//len(stab)
    hist[s,"labeled-raw"]+=orbit*outside_orbit*raw
    hist[s,"labeled-good"]+=orbit*outside_orbit*good
    if good:
        largest[s]=max(largest[s],max((m.bit_count() for m in blocks),default=0))

print("s=number of singleton rows. columns: skeletons(S4xS12), S12 raw/good, S4xS12 raw/good, fully labeled good, maximum singleton rows sharing one point")
for s in range(7):
    assert hist[s,"labeled-raw"]==comb(6,s)*48**s*perm(66,6-s)
    print(s,*(hist[s,k] for k in ("skeletons","S12-raw","S12-good","both-raw","both-good","labeled-good")),largest[s])
assert hist[0,"S12-good"]==12055 and hist[0,"both-good"]==606
print("total compatible S4xS12 orbits:",sum(hist[s,"both-good"] for s in range(7)))
print("single-point block: (number of rows, number of compatible colorings) -> number of row subsets",
      sorted(Counter((m.bit_count(),block_counts(m,identity)[1]) for m in range(1,64)).items()))
```
