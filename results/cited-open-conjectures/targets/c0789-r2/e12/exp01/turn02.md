```python
from itertools import combinations, permutations
from collections import deque
import numpy as np

p, inf = 127, 127
F, I = (1 << p) - 1, 1 << inf
Q = {x*x % p for x in range(1, p)}
R = sum(1 << x for x in Q)
def rot(w, t):
    return ((w << t) & F) | (w >> (p-t))
def bits(w):
    while w:
        b = w & -w
        yield b.bit_length()-1
        w ^= b

seed = sum(1 << x for x in
           [6,9,19,37,57,64,65,66,69,73,78,79,82,90,96,99,100,102,105,110])
neg_inv = [inf] + [-pow(x,-1,p) % p for x in range(1,p)] + [0]
orbit = {seed}
todo = deque([seed])
while todo:
    w = todo.popleft()
    for z in ((w & I) | rot(w & F,1), sum(1 << neg_inv[x] for x in bits(w))):
        if z not in orbit:
            orbit.add(z)
            todo.append(z)
assert len(orbit) == 56896

# Seek a compact obstruction shared by the 30 simplex choices.
for H in [(inf,0,1,2,3,4,5), (inf,0,1,2,4,8,16)]:
    M = sum(1 << x for x in H)
    outside = sorted(set(range(128)) - set(H))
    ix = {x:i for i,x in enumerate(outside)}
    tri = np.triu_indices(121,1)
    layers = {}
    seen = set()
    for w in orbit:
        u = w & M
        if u.bit_count() != 4:
            continue
        z = w ^ u
        assert z not in seen
        seen.add(z)
        if u not in layers:
            layers[u] = np.zeros((121,121), dtype=np.int16)
        pts = [ix[x] for x in bits(z)]
        layers[u][np.ix_(pts,pts)] += 1
    layers = {u:t[tri] for u,t in layers.items()}
    codes = sorted({tuple(sorted(
        sum(1 << x for x,l in zip(H,L) if (a&l).bit_count()%2)
        for a in range(1,8))) for L in permutations(range(1,8))})
    assert len(codes) == 30 and len(layers) == 35
    counts = np.stack([sum(layers[u] for u in C) for C in codes])
    union = sum(layers.values())
    j = int(union.argmin())
    def pair(j):
        return outside[tri[0][j]], outside[tri[1][j]]
    print("H",H,"all tetrads, ignoring simplex: blocks",len(seen),
          "minimum",int(union[j]),"pair",pair(j))
    uncovered = np.ones(30, dtype=bool)
    while uncovered.any():
        j = int(((counts < 2) & uncovered[:,None]).sum(axis=0).argmax())
        hit = (counts[:,j] < 2) & uncovered
        assert hit.any()
        print("witness pair",pair(j),"simplex ids with multiplicity 0:",
              np.flatnonzero(hit & (counts[:,j] == 0)).tolist(),
              "with multiplicity 1:",np.flatnonzero(hit & (counts[:,j] == 1)).tolist())
        uncovered &= ~hit

# Independent shell-completeness audit, stage 1: look for complementary
# information sets preserved by a large cyclic subgroup of PSL(2,127).
def rank(rows):
    basis = {}
    for w in rows:
        while w:
            j = w.bit_length()-1
            if j not in basis:
                basis[j] = w
                break
            w ^= basis[j]
    return len(basis)
G = [rot(R,i) | I for i in range(64)]
assert rank(G) == 64
def cycles(g):
    unseen = set(range(128))
    out = []
    while unseen:
        x = min(unseen)
        c = []
        while x in unseen:
            unseen.remove(x)
            c.append(x)
            x = g[x]
        assert x == c[0]
        out.append(c)
    return out
def power(g, k):
    h = list(range(128))
    for _ in range(k):
        h = [g[x] for x in h]
    return h

for a in range(p):
    ns = [inf] + [(a-pow(x,-1,p))%p for x in range(1,p)] + [a]
    if sorted(map(len,cycles(ns))) == [64,64]:
        break
else:
    raise AssertionError("no nonsplit torus generator")
root = next(b for b in range(2,p) if pow(b,63,p)!=1
            and pow(b,42,p)!=1 and pow(b,18,p)!=1)
sp = [root*root*x%p for x in range(p)] + [inf]
for typ, k, g in [('nonsplit',1,ns), ('split',1,sp), ('nonsplit',2,ns),
                  ('split',3,sp), ('nonsplit',4,ns), ('split',7,sp),
                  ('nonsplit',8,ns), ('split',9,sp)]:
    C = cycles(power(g,k))
    d = max(map(len,C))
    big = [c for c in C if len(c)==d]
    small = [c for c in C if len(c)==1]
    good = False
    for fixed in combinations(small,64 % d):
        for cc in combinations(big,64 // d):
            M = sum(1 << x for c in (*fixed,*cc) for x in c)
            if rank(w & M for w in G) == 64:
                assert rank(w & ~M for w in G) == 64
                print("audit information set:",typ,"a",a,"primitive root",root,
                      "power",k,"order",d,"first cycle entries",[c[0] for c in (*fixed,*cc)],
                      "mask",hex(M),flush=True)
                for side in [M,((1<<128)-1)^M]:
                    print("known orbit counts at information weights 0..7:",
                          [sum((w & side).bit_count()==j for w in orbit) for j in range(8)])
                good = True
                break
        if good:
            break
    if good:
        break
else:
    print("No complementary cyclic information sets found in audit.")
```
