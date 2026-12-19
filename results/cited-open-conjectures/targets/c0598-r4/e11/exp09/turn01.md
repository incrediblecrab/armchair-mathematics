```python
from itertools import product, combinations, permutations
from collections import Counter
import numpy as np

def norm(v):
    a = next(x for x in v if x)
    return tuple(a*x % 3 for x in v)

V = [v for v in product(range(3), repeat=4) if any(v) and norm(v) == v]
idx = {v:i for i,v in enumerate(V)}
def sp(a,b):
    return (a[0]*b[1]-a[1]*b[0]+a[2]*b[3]-a[3]*b[2]) % 3
def span(a,b):
    return tuple(sorted((idx[a], idx[b],
        idx[norm(tuple((x+y)%3 for x,y in zip(a,b)))],
        idx[norm(tuple((x-y)%3 for x,y in zip(a,b)))])))

L = sorted({span(a,b) for a,b in combinations(V,2) if sp(a,b)})
edge = {}
dual = []
for i,l in enumerate(L):
    for u,v in combinations(range(4),2):
        edge[l[u],l[v]] = edge[l[v],l[u]] = (i,(u^v)-1)
    dual.append(L.index(tuple(j for j,p in enumerate(V)
                              if all(not sp(p,V[a]) for a in l))))
assert (len(V),len(L),len(edge)) == (40,90,1080)
assert all(dual[dual[i]] == i and set(L[i]).isdisjoint(L[dual[i]]) for i in range(90))
A = np.array(list(product(range(3),repeat=9)), dtype=np.uint8)

# Exact table on a polar plane. Its radical is isolated; only the other
# twelve vertices can participate in a P6 contained in the plane.
x = 0
plane = [i for i,p in enumerate(V) if i != x and not sp(p,V[x])]
plines = [i for i,l in enumerate(L) if set(l) <= set(plane)]
assert (len(plane),len(plines)) == (12,9)
slot = {l:i for i,l in enumerate(plines)}
pairs = list(combinations(range(6),2))
pairbit = {p:1<<i for i,p in enumerate(pairs)}
ispath = np.zeros(1<<15, dtype=np.uint8)
for p in permutations(range(6)):
    ispath[sum(pairbit[tuple(sorted(e))] for e in zip(p,p[1:]))] = 1
assert ispath.sum() == 360
counts = np.zeros(len(A),dtype=np.int32)
for S in combinations(plane,6):
    mask = np.zeros(len(A),dtype=np.uint16)
    for bit,(i,j) in enumerate(pairs):
        e = edge.get((S[i],S[j]))
        if e is not None:
            l,d = e
            mask |= (A[:,slot[l]] != d).astype(np.uint16) << bit
    counts += ispath[mask]
print("plane vertices and lines:",plane,plines)
print("plane assignments by exact number of induced P6 vertex sets:",
      sorted(Counter(map(int,counts)).items()),flush=True)

# Independent local filter on the nine incident line choices at x.
# L and L^perp give anticomplete C4s. If x hits both and hits one
# only once, an induced P6 runs through x, regardless of either C4
# matching. If x hits one twice, those neighbors must be opposite
# on that C4, forcing its deletion matching.
star = [i for i,l in enumerate(L) if x in l]
assert len(star) == 9
hit = np.zeros((len(A),40),dtype=np.uint8)
for j,l in enumerate(star):
    for v in L[l]:
        if v != x:
            hit[:,v] = A[:,j] != edge[x,v][1]
assert np.all(hit.sum(axis=1) == 18)
bad = np.zeros(len(A),dtype=np.int16)
forced = np.zeros_like(bad)
for i,l in enumerate(L):
    j = dual[i]
    if i >= j or x in l or x in L[j]:
        continue
    a = hit[:,list(l)].sum(axis=1)
    b = hit[:,list(L[j])].sum(axis=1)
    assert a.max() <= 3 and b.max() <= 3
    bad += ((a == 1) & (b > 0)) | ((b == 1) & (a > 0))
    forced += ((a == 2) & (b > 0)).astype(np.int16)
    forced += ((b == 2) & (a > 0)).astype(np.int16)
print("star assignments by number of unavoidable bad perpendicular pairs:",
      sorted(Counter(map(int,bad)).items()))
print("surviving star assignments by number of forced other line choices:",
      sorted(Counter(map(int,forced[bad==0])).items()),flush=True)

# A reproducible full assignment as a control: deletion digit zero
# on every lexicographically sorted line. Enumerate paths by extension,
# excluding the closed neighborhoods of all earlier path vertices.
N = [sum(1<<v for v in range(40) if (u,v) in edge and edge[u,v][1] != 0)
     for u in range(40)]
assert all(m.bit_count() == 18 for m in N)
totals = Counter()
witness = None
def visit(p,available):
    global witness
    u = p[-1]
    if len(p) == 6:
        if p[0] < u:
            totals[6] += 1
            if witness is None:
                witness = p
        return
    m = available & N[u]
    nxt = available & ~(N[u] | (1<<u))
    while m:
        bit = m & -m
        m ^= bit
        visit(p+(bit.bit_length()-1,),nxt)
for u in range(40):
    visit((u,), (1<<40)-1)
assert witness is not None
assert all(bool(N[witness[i]] >> witness[j] & 1) == (j == i+1) for i,j in pairs)
print("all-zero assignment: exact P6 count, first ordered witness, coordinates:",
      totals[6],witness,[V[v] for v in witness])
```
