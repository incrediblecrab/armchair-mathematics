```python
from itertools import permutations, product
from collections import Counter
from random import Random

A = [tuple((i+k) % 8 for k in range(5)) for i in range(8)] + [tuple(range(3,8))]*2
B = [tuple(i for i,row in enumerate(A) if j in row) for j in range(8)]
T = ((0,1,6), (4,0,7), (5,6,0), (6,7,1), (7,5,2))
W = (4,1,5,1,4,1,5)
cap = (None,4,5,5,4,4,5)  # None is the double {4,5}.
assert [set((W[p-1],W[p]))-{1} for p in range(7)] == [
    {4,5} if c is None else {c} for c in cap]

def cycle(row):
    return tuple(zip(row,row[1:]+row[:1]))

# One representative for every possible start-parity signature of each
# triangle column. Rim labels 10,11,12 denote B0,B1,B2 in B neighbor lists.
def triangle_orders(j):
    nxt, prev = 10+(j+1)%3, 10+(j-1)%3
    out = {}
    for d in (1,2,3):
        slots = [p for p in range(7) if p not in (0,d)]
        for perm in permutations(B[j]):
            row = [None]*7
            row[0], row[d] = nxt, prev
            for p,r in zip(slots,perm):
                row[p] = r
            key = sum(1<<r for p,r in zip(slots,perm) if cap[-p]!=cap[(d-p)%7])
            out.setdefault(key,(d,tuple(row)))
    assert len(out)==16
    return tuple(out[k] for k in sorted(out))

# Bit x is a choice of eight independent heptagon 4/5 swaps, normalized at B0.
ALL = sum(1<<x for x in range(0,256,2))
F = {(j,k,t):sum(1<<x for x in range(0,256,2) if (((x>>j)^(x>>k))&1)==t)
     for j,k,t in product(range(8),range(8),range(2))}

def construct(ar,br):
    a,b = next((a,b) for a,b in product(cycle(ar[8]),cycle(ar[9]))
               if set(a).isdisjoint(b))
    def eq(j,k,u,v,diff=0):
        return 0 if u is None or v is None else F[j,k,(u^v^diff)&1]
    for si,s in enumerate(T):
        starts = s + tuple(9 if j in a else 8 for j in range(3,8))
        offsets = [r.index(v) for r,v in zip(br,starts)]
        c = [{r:cap[(p-o)%7] for p,r in enumerate(row)}
             for row,o in zip(br,offsets)]
        ways = ALL
        for j,k in ((0,1),(1,2),(2,0)):
            ways &= eq(j,k,c[j][10+k],c[k][10+j],1)
        if not ways:
            continue
        for r,(j,k) in ((8,a),(9,b)):
            ways &= eq(j,k,c[j][r],c[k][r])
        choices = []
        for r,row in enumerate(ar):
            masks = [eq(j,k,c[j][r],c[k][r]) for j,k in cycle(row)]
            eligible = 0
            for m in masks:
                eligible |= m
            ways &= eligible
            choices.append(masks)
        if not ways:
            continue
        flag = ways & -ways
        x = flag.bit_length()-1
        bw = [tuple(w^((x>>j)&1) if w>=4 else w
                    for p in range(7) for w in [W[(p-o)%7]])
              for j,o in enumerate(offsets)]
        aw = []
        for r,row in enumerate(ar):
            p = next(p for p,m in enumerate(choices[r]) if m&flag)
            j = row[p]
            opposite = c[j][r] ^ ((x>>j)&1) ^ 1
            word = (opposite,1,2,1,3)
            aw.append(tuple(word[(i-p)%5] for i in range(5)))
        return aw+bw,si
    raise AssertionError(("template missed layout",ar,br))

# Independent verification: reconstruct the cubic graph and inspect the
# subgraph induced by each strong class's endpoints, including all joins.
def verify(ar,br,words):
    rows = [tuple(10+j for j in row) for row in ar] + list(br)
    E = {}
    base = [5*r for r in range(10)] + [50+7*j for j in range(8)]
    def add(u,v,c):
        e = tuple(sorted((u,v)))
        assert u!=v and e not in E
        E[e] = c
    for r,row in enumerate(rows):
        for p,k in enumerate(row):
            u = base[r]+p
            add(u,base[r]+(p+1)%len(row),words[r][p])
            if r<k:
                add(u,base[k]+rows[k].index(r),0)
    deg = Counter(v for e in E for v in e)
    assert len(E)==159 and len(deg)==106 and set(deg.values())=={3}
    sizes = []
    for c in range(6):
        edges = {e for e,w in E.items() if w==c}
        U = {v for e in edges for v in e}
        assert len(U)==2*len(edges)
        if c>=2:
            assert {e for e in E if e[0] in U and e[1] in U} == edges
        sizes.append(len(edges))
    assert sum(sizes)==159
    return tuple(sizes)

baseB = [((10+(j+1)%3,10+(j-1)%3)+B[j]) if j<3 else B[j] for j in range(8)]
words,i = construct(A,baseB)
print("Canonical A: index order from hypothesis. Canonical B: next, previous triangle neighbor first, then ascending A.")
print("Forward words A0..9:",' '.join(''.join(map(str,w)) for w in words[:10]))
print("Forward words B0..7:",' '.join(''.join(map(str,w)) for w in words[10:]))
print("All joins 0; sizes:",verify(A,baseB,words),"selected starts:",T[i])

opts = [triangle_orders(j) for j in range(3)]
pent = [(3,)+p for p in permutations(range(4,8)) if p[0]<p[-1]]
hits,strata,peripheral_orders = Counter(),Counter(),set()
rng = Random(260106159)
for n,opt in enumerate(product(*opts)):
    ar = [tuple(rng.sample(r,len(r))) for r in A[:8]] + [pent[n%12],pent[n//12%12]]
    br = [row for d,row in opt]+[tuple(rng.sample(r,len(r))) for r in B[3:]]
    words,i = construct(ar,br)
    sizes = verify(ar,br,words)
    assert sizes[:4]==(53,44,10,10) and sizes[4]+sizes[5]==42
    hits[T[i]] += 1
    strata[tuple(d for d,row in opt)] += 1
    peripheral_orders.add(tuple(ar[8:]))
print("Direct full-graph certificates:",sum(hits.values()),"distance strata:",len(strata),
      "A8/A9 order pairs:",len(peripheral_orders))
print("First passing start triple counts:",sorted(hits.items()))
```
