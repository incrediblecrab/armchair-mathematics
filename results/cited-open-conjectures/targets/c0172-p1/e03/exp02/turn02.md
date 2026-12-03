```python
from itertools import product, combinations
from collections import Counter
from math import perm

C = range(4)
O, L, R = (0,2,8,3), (0,1,7,3), (1,4,8,7)
F = [(0,1,6),(0,2,4),(0,4,6),(1,4,6),(2,4,8),(3,5,7),(3,5,8),(5,7,8)]
def canon(w):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in w)
W = sorted({canon(w) for w in product(C,repeat=4)})
idx = {w:i for i,w in enumerate(W)}
def wi(w):
    return idx[canon(w)]
def word(w):
    return ''.join(map(str,w))
def mask(xs):
    k = 0
    for x in xs:
        k |= 1 << x
    return k
# Once three colors have been seen, union with any future mask stays satisfied.
def sat(k):
    return 15 if k.bit_count() >= 3 else k
def labels(S):
    return sum(perm(4,len(set(w))) for i,w in enumerate(W) if S>>i&1)
def words(S):
    return [word(w) for i,w in enumerate(W) if S>>i&1]

def filling(m,rot,marks):
    q = tuple((rot+i)%4 for i in C)
    a,x,b,y = q
    p = (x,)+tuple(range(4,3+m))+(y,)
    n = 3+m
    faces = [(z,u,v) for u,v in zip(p,p[1:]) for z in (a,b)]
    guards = [f for j,f in enumerate(faces) if marks>>j&1]
    adj = [set() for _ in range(n+len(guards))]
    for f in faces:
        for i,j in combinations(f,2):
            adj[i].add(j)
            adj[j].add(i)
    for g,f in enumerate(guards,n):
        for i in f:
            adj[i].add(g)
            adj[g].add(i)
    rows = [set() for _ in W]
    for i,w in enumerate(W):
        for inner in product(C,repeat=m-1):
            c = list(w+inner)
            for f in guards:
                k = mask(c[j] for j in f)
                if k.bit_count()!=3:
                    break
                c.append((15^k).bit_length()-1)
            else:
                masks = [mask(c[j] for j in nb) for nb in adj]
                if all(masks[j].bit_count() >= min(3,len(adj[j])) for j in range(4,len(c))):
                    rows[i].add(tuple(sat(k) for k in masks[:4]))
    return rows

caps = {}
right = {}
for m in (1,2,3):
    for rot in (0,1):
        for marks in range(1<<(2*m)):
            rows = filling(m,rot,marks)
            S = sum(1<<i for i,row in enumerate(rows) if row)
            caps[m,rot,marks] = S
            if m>=2 and marks==(1<<(2*m))-1:
                assert all(row <= {(15,15,15,15)} for row in rows)
                right[m,rot] = S
print("Terminal specifications and distinct partially tested supports:",len(caps),len(set(caps.values())))

adj = [set() for _ in range(9)]
for cyc in F+[O,L,R]:
    for u,v in zip(cyc,cyc[1:]+cyc[:1]):
        adj[u].add(v)
        adj[v].add(u)
# A row retains labeled colors on BOTH rims and the outer vertex 2's mask.
# Test whether every such row has a realizing map already satisfying all
# four L corners and all outer corners except possibly 2, without a child.
raw = {k:set() for k in right}
dom = {k:set() for k in right}
for i,w in enumerate(W):
    for extras in product(C,repeat=5):
        c = dict(zip(O,w))
        c.update(zip((1,4,5,6,7),extras))
        masks = [sat(mask(c[j] for j in nb)) for nb in adj]
        if masks[5]!=15 or masks[6]!=15:
            continue
        r = wi(c[j] for j in R)
        l = tuple(c[j] for j in L)
        key = (i,l,masks[2])
        for k,S in right.items():
            if S>>r&1:
                raw[k].add(key)
                # The guarded R supplies a saturated mask at 1,4,8,7.
                if masks[0]==masks[3]==15:
                    dom[k].add(key)
assert raw==dom
print("Dominance check, labeled seam rows per R choice:",{k:len(v) for k,v in raw.items()})

# Because the parent supplies saturated masks at every L corner, its union
# there with ANY child masks passes. Child 2 is not tested prematurely.
# The only unsaturated output mask can be at outer vertex 2, outside L.
D4 = [tuple((a+s*j)%4 for j in C) for a in C for s in (1,-1)]
trans = {}
for k,rows in dom.items():
    for p in D4:
        weak,strong = [0]*15,[0]*15
        for i,l,k2 in rows:
            j = wi(l[t] for t in p)
            weak[i] |= 1<<j
            if k2==15:
                strong[i] |= 1<<j
        trans[k,p] = tuple(weak),tuple(strong)
def apply(row,S):
    return sum(1<<i for i,b in enumerate(row) if S&b)
T = set(trans.values())
front = set(caps.values())
visited = set()
allclosed = set()
depth = 0
while front:
    depth += 1
    visited |= front
    nxt,closed = set(),set()
    for S in front:
        for weak,strong in T:
            nxt.add(apply(weak,S))
            closed.add(apply(strong,S))
    print("New source supports, successor supports, free-root sizes at first-use depth",
          depth,len(front),len(nxt),dict(sorted(Counter(labels(s) for s in closed).items())))
    allclosed |= closed
    front = nxt-visited
common = (1<<15)-1
for S in allclosed:
    common &= S
print("Local operations, distinct transfer pairs, reachable sources, distinct tested root supports:",
      len(trans),len(T),len(visited),len(allclosed))
print("All-depth common labeled root words:",labels(common),"orbits:",words(common))
print("Smallest root supports:",[words(S) for S in sorted(allclosed) if labels(S)==min(map(labels,allclosed))])
print("Empty free-root table reachable:",0 in allclosed)
```
