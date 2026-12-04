```python
from itertools import product, combinations
from collections import Counter
import os, pickle, tempfile

# Corners 0,1,2,3 in cyclic order. Orientation o uses the directed
# path o -> (o+2)%4. Digit bits 1,2 mark its left/right pole triangles.
def tile(o, word):
    k = len(word)
    p, q = (o+1)%4, (o+3)%4
    path = [o, *range(4, 4+k-1), (o+2)%4]
    n = 4+k-1
    faces, guards = [], []
    for i, d in enumerate(word):
        a,b = path[i:i+2]
        for pole,bit in ((p,1),(q,2)):
            if d & bit:
                guards.append((n,a,b,pole))
                faces.extend(((a,b,n),(b,pole,n),(pole,a,n)))
                n += 1
            else:
                faces.append((a,b,pole))
    adj = [set() for _ in range(n)]
    for f in faces:
        for a,b in combinations(f,2):
            assert a != b
            adj[a].add(b); adj[b].add(a)
    edges = sum(map(len,adj))//2
    assert n-edges+len(faces) == 1
    boundary = {tuple(sorted((i,(i+1)%4))) for i in range(4)}
    inc = Counter(tuple(sorted(e)) for f in faces for e in combinations(f,2))
    assert {e for e,v in inc.items() if v==1} == boundary
    assert set(inc.values()) <= {1,2}
    return adj, guards, faces

def canonical(c):
    ren = {}
    return tuple(ren.setdefault(x,len(ren)) for x in c)

patterns = [c for c in product(range(4),repeat=4) if c==canonical(c)]
def mask(xs):
    m=0
    for x in xs: m |= 1<<x
    return m

def tabulate(o,w):
    adj, guards, faces = tile(o,w)
    first_guard = 4+len(w)-1
    deg = tuple(len(s) for s in adj[:4])
    rows = {}
    for c in patterns:
        values = set()
        for mid in product(range(4),repeat=len(w)-1):
            base = c+mid
            if any(len({base[a],base[b],base[p]})!=3 for _,a,b,p in guards):
                continue
            for tips in product(range(4),repeat=len(guards)):
                colors = base+tips
                if any(mask(colors[x] for x in adj[v]).bit_count()<min(3,len(adj[v]))
                       for v in range(4,first_guard)):
                    continue
                m = tuple(mask(colors[x] for x in s) for s in adj[:4])
                values.add(m)
        rows[c] = sorted(values)
    incident = tuple(tuple(sorted(s)) for s in adj[:4])
    return deg,rows,incident,faces

tiles = {(o,''.join(map(str,w))):tabulate(o,w)
         for k in (1,2) for o in (0,1) for w in product(range(4),repeat=k)}

# e is a corner of skeleton degree two (then all its edges belong to
# this tile), or -1. Every other skeleton vertex has degree >=3.
def maximal_rows(item,e):
    deg,rows,_,_ = item
    ans = []
    for c in patterns:
        packed = set()
        for row in rows[c]:
            if e>=0 and row[e].bit_count()<min(3,deg[e]):
                continue
            packed.add(sum((15 if i==e or m.bit_count()>=3 else m)<<(4*i)
                           for i,m in enumerate(row)))
        maximal = []
        for m in sorted(packed,key=int.bit_count,reverse=True):
            if not any((t&m)==m for t in maximal):
                maximal.append(m)
        ans.append(tuple(sorted(maximal)))
    return tuple(ans)

def contained(t,u):
    return all(all(any((x&y)==x for y in b) for x in a)
               for a,b in zip(t,u))

directory = tempfile.mkdtemp(prefix="vh_disk_")
with open(os.path.join(directory,"tables.pkl"),"xb") as f:
    pickle.dump((patterns,tiles),f)

print("state directory:",directory)
print("oriented words:",len(tiles),"canonical corner patterns:",len(patterns))
print("exact joint mask rows by length:",
      {k:sum(sum(map(len,t[1].values())) for (_,w),t in tiles.items() if len(w)==k)
       for k in (1,2)})
for e in (-1,0,1,2,3):
    classes={}
    for key,t in tiles.items():
        classes.setdefault(maximal_rows(t,e),[]).append(key)
    hard=[t for t in classes if not any(u!=t and contained(u,t) for u in classes)]
    assert all(any(contained(h,t) for h in hard) for t in classes)
    print("extreme",e,"distinct tables",len(classes),"inclusion-minimal",len(hard),
          "representatives",[(classes[h][0],sum(map(len,h))) for h in hard])
```

