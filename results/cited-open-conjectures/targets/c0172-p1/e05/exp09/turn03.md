```python
from itertools import product, permutations, combinations
from collections import Counter
from math import prod

outer = (0,2,8,3)
holes = ((0,1,7,3),(1,4,8,7))
frame_faces = ((0,1,6),(0,2,4),(0,4,6),(1,4,6),
               (2,4,8),(3,5,7),(3,5,8),(5,7,8))
library = {
    "R": ("031310012","021330012","031310002"),
    "A": ("011120020","011120030","021130030","021110030")
}
def edges(f):
    return [tuple(sorted(e)) for e in zip(f,f[1:]+f[:1])]
def tile(s,t):
    triangles = list(frame_faces)
    guarded = []
    n = 9
    for h,(r,k,g) in zip(holes,(s,t)):
        p,x,q,y = (h[(r+j)%4] for j in range(4))
        path = (x,*range(n,n+k-1),y)
        n += k-1
        for j,pole in enumerate((p,q)):
            for a,b in zip(path,path[1:]):
                f = (pole,a,b)
                if g>>j&1:
                    guarded.append(f)
                else:
                    triangles.append(f)
    for i,(a,b,c) in enumerate(guarded,n):
        triangles.extend(((a,b,i),(b,c,i),(c,a,i)))
    ec = Counter(e for f in triangles for e in edges(f))
    assert {e for e,z in ec.items() if z==1} == set(edges(outer))
    assert set(ec.values()) == {1,2}
    ns = [set() for _ in range(n+len(guarded))]
    for a,b in ec:
        ns[a].add(b)
        ns[b].add(a)
    assert len(ns)-len(ec)+len(triangles)==1 and ns[2]=={0,4,8}
    return n,guarded,ns

def witness(kind,n,guarded,ns):
    for word in library[kind]:
        for mid in product(range(4),repeat=n-9):
            c = list(map(int,word))+list(mid)
            for f in guarded:
                used = {c[v] for v in f}
                if len(used)!=3:
                    break
                c.append(6-sum(used))
            else:
                masks = tuple(sum(1<<a for a in {c[u] for u in nb}) for nb in ns)
                deficient = [v for v,m in enumerate(masks)
                             if m.bit_count()<min(3,len(ns[v]))]
                if deficient == ([] if kind=="R" else [2]):
                    assert kind=="R" or masks[2].bit_count()==2
                    return tuple(c[v] for v in outer), tuple(masks[v] for v in outer)
    raise AssertionError(("uncovered tile",kind,s,t))

specs = tuple(product(range(2),(2,3),range(4)))
local = {}
for s,t in product(specs,repeat=2):
    n,g,ns = tile(s,t)
    for kind in library:
        local[kind,s,t] = witness(kind,n,g,ns)

host = tuple(map(int,"01231320132"))
path = list(range(5))
cells = []
for new,i in enumerate((1,2,3,1,2,1),5):
    cells.append((path[i-1],path[i],path[i+1],new))
    path[i] = new
P = list(permutations(range(4)))
pm = {p:tuple(sum(1<<p[j] for j in range(4) if m>>j&1) for m in range(16)) for p in P}

for full in (True,False):
    tables = []
    for j,h in enumerate(cells):
        kind = "A" if j==1 else "R"
        rows = Counter()
        for s,t in product(specs,repeat=2):
            if full and (s[2],t[2])!=(3,3):
                continue
            w,m = local[kind,s,t]
            for r,d in product(range(4),(1,-1)):
                order = [(r+d*i)%4 for i in range(4)]
                target = tuple(host[h[k]] for k in order)
                p = next(p for p in P if tuple(p[a] for a in w)==target)
                row = [0]*4
                for i,k in enumerate(order):
                    row[k] = pm[p][m[i]]
                rows[tuple(row)] += 1
        tables.append(rows)
    total = prod(sum(t.values()) for t in tables)
    min_seen,deficient_counts = [],[]
    for v in range(11):
        state = Counter({0:1})
        for h,tab in zip(cells,tables):
            contrib = Counter()
            for row,n in tab.items():
                contrib[row[h.index(v)] if v in h else 0] += n
            joined = Counter()
            for m,a in state.items():
                for x,b in contrib.items():
                    joined[m|x] += a*b
            state = joined
        assert sum(state.values())==total
        min_seen.append(min(m.bit_count() for m in state))
        deficient_counts.append(sum(n for m,n in state.items() if m.bit_count()<3))
    print("full" if full else "all", "layouts",total,
          "distinct selected mask rows by cell",[len(t) for t in tables],
          "minimum actual joined neighbor-color counts",min_seen,
          "failing layout counts by host vertex",deficient_counts)
    assert not any(deficient_counts)
```
