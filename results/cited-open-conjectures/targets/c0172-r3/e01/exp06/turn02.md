```python
from itertools import product
from collections import Counter

J = range(5)
colors = range(4)
def bits(xs):
    return sum(1 << x for x in set(xs))
def sat(m):
    return 15 if m.bit_count() >= 3 else m
def norm(p):
    order = list(dict.fromkeys(p))
    order += [x for x in colors if x not in order]
    return tuple(order.index(x) for x in p), tuple(order.index(x) for x in colors)

rims = [p for p in product(colors, repeat=5) if all(p[i-1] != p[i] for i in J)]
patterns = sorted({norm(p)[0] for p in rims})
start = frozenset((p,tuple(sat(bits((h,p[i-1],p[(i+1)%5]))) for i in J))
                  for p in patterns for h in colors if h not in p)
edges = {}
for r in J:
    i,o = r,0
    cross = {(i,o)}
    guards = []
    for c in "OOOIIIOIOI":
        if c == "O":
            o = (o+1)%5
        else:
            guards.append((i,(i+1)%5,o))
            i = (i+1)%5
        cross.add((i,o))
    for p in patterns:
        e = []
        for q in rims:
            if not all(len({p[a],p[b],q[z]}) == 3 for a,b,z in guards):
                continue
            gain = tuple(bits(q[b] for a,b in cross if a==j) for j in J)
            new,perm = norm(q)
            masks = tuple(sat(bits([perm[q[j-1]],perm[q[(j+1)%5]]] +
                                  [perm[p[a]] for a,b in cross if b==j])) for j in J)
            e.append((gain,(new,masks),q))
        edges[r,p] = e

from functools import lru_cache
@lru_cache(None)
def moves(s,r):
    p,m = s
    return frozenset(t for g,t,q in edges[r,p]
                     if all((x|y).bit_count()>=3 for x,y in zip(m,g)))
def image(T,r):
    return frozenset().union(*(moves(s,r) for s in T))
def done(s):
    return s[1] == (15,)*5

# Enumerate the unpruned powerset graph, not just its inclusion antichain.
tables = [start]
tid = {start:0}
nextrow = []
for T in tables:
    row = []
    for r in J:
        U = image(T,r)
        if U not in tid:
            tid[U] = len(tables)
            tables.append(U)
        row.append(tid[U])
    nextrow.append(row)
print("exact powerset graph:",len(tables),"tables")
for k,T in enumerate(tables[:60]):
    print(k,len(T),sum(map(done,T)),nextrow[k])

# Try to reduce the certificate to transitions between fully satisfied rims.
A = frozenset(s for T in tables for s in T if done(s))
P = sorted(A)
print("fully satisfied patterns:",[s[0] for s in P])
for s in P:
    print("from",s[0],[[j for j,t in enumerate(P) if t in moves(s,r)] for r in J])
print("accepted states after first sleeve:",
      [[j for j,t in enumerate(P) if t in image(start,r)] for r in J])
live = A
while True:
    new = frozenset(s for s in live if all(moves(s,r)&live for r in J))
    if live == new:
        break
    live = new
print("online extendible fully satisfied patterns:",[s[0] for s in sorted(live)])

# A common invariant need not consist only of fully satisfied states.
K = frozenset.intersection(*(image(start,r) for r in J))
sizes = []
while True:
    sizes.append((len(K),sum(map(done,K))))
    L = K.intersection(*(image(K,r) for r in J))
    if K==L:
        break
    K=L
print("common invariant trimming:",sizes)
if K and any(map(done,K)):
    # Delete one state at a time followed by closure trimming.
    def trim(T):
        while T:
            U = T.intersection(*(image(T,r) for r in J))
            if U==T:
                break
            T=U
        return T
    import random
    rng=random.Random(23)
    best=K
    for _ in range(60):
        S=K
        order=sorted(S)
        rng.shuffle(order)
        for s in order:
            if s in S:
                V=trim(S-{s})
                if any(map(done,V)):
                    S=V
        if len(S)<len(best):
            best=S
    B=sorted(best)
    print("small invariant:",len(B))
    for j,t in enumerate(B):
        # Predecessors, in rotation order; the invariant is reproduced as a set.
        print(j,t,[next(k for k,s in enumerate(B) if t in moves(s,r)) for r in J])
```
