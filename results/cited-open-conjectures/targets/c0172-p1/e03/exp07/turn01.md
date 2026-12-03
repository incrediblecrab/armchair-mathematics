```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from pysat.solvers import Solver

def adjacency(n, faces):
    a = [set() for _ in range(n)]
    for f in faces:
        for u, v in combinations(f, 2):
            a[u].add(v)
            a[v].add(u)
    return a

def mask(colors):
    m = 0
    for c in colors:
        m |= 1 << c
    return m

def grid(x, y):
    return 7*y + x

offset = [(0,0), (1,0), (2,0), (2,1), (1,1)]
rims = [tuple(grid(t+x,t+y) for x,y in offset) for t in (1,2)]
A, B = rims
assert (A[4], A[3]) == (B[0], B[1])
faces = []
for x in range(6):
    for y in range(4):
        a,b,c,d = [grid(x+i,y+j) for i,j in [(0,0),(1,0),(1,1),(0,1)]]
        faces += [(a,b,c),(a,c,d)]
removed = {frozenset(r[i] for i in f) for r in rims
           for f in [(0,1,4),(1,3,4),(1,2,3)]}
faces = [f for f in faces if frozenset(f) not in removed]
assert len(faces) == 42
frame = adjacency(35, faces + [(A[3],A[4])])

def capfaces(d):
    fs = []
    for i in range(5):
        j = (i+1)%5
        if d >> i & 1:
            fs += [(i,j,5+i),(j,5+j,5+i)]
        else:
            fs += [(i,j,5+j),(i,5+j,5+i)]
    return tuple(fs + [(10,5+i,5+(i+1)%5) for i in range(5)])

# Seek certificates surviving *every* guard subset: all potential guard
# triangles rainbow, and all six cap-interior stars valid even before guards.
# A miss in this sufficient search is not an unrestricted UNSAT result.
words = [w for w in product(range(4), repeat=5)
         if all(w[i] != w[i-1] for i in range(5))]
inners = [w+(h,) for w in words for h in range(4) if h not in w]
tables = []
for d in range(32):
    adj = adjacency(11, capfaces(d))
    ins = [tuple(u for u in adj[i] if 5 <= u) for i in range(5)]
    tab = {}
    for w in words:
        states = {}
        for q in inners:
            c = w+q
            if any(c[i] == c[u] for i in range(5) for u in ins[i]):
                continue
            if any(mask(c[u] for u in adj[v]).bit_count() < min(3,len(adj[v]))
                   for v in range(5,11)):
                continue
            m = tuple(mask(c[u] for u in ns) for ns in ins)
            states.setdefault(m,q)
        if states:
            tab[w] = states
    tables.append(tab)
print("cap histogram (labeled rim words, distinct actual-mask records):",
      sorted(Counter((len(t),sum(map(len,t.values()))) for t in tables).items()))

def lit(v,c):
    return 4*v+c+1

def frame_solver():
    s = Solver(name='g3')
    for v,ns in enumerate(frame):
        s.add_clause([lit(v,c) for c in range(4)])
        for c,h in combinations(range(4),2):
            s.add_clause([-lit(v,c),-lit(v,h)])
        # Use the final threshold, but seek a witness from grid neighbors alone.
        k = 3 if any(v in r for r in rims) else min(3,len(ns))
        for forbidden in combinations(range(4),k-1):
            s.add_clause([lit(u,c) for u in sorted(ns)
                          for c in range(4) if c not in forbidden])
    return s

aw = [w for w in words if (w[4],w[3]) == (0,1)]
bw = [w for w in words if (w[0],w[1]) == (0,1)]
ds = {w:[d for d,t in enumerate(tables) if w in t] for w in words}
rects = []
accepted = 0
with frame_solver() as s:
    for a,b in product(aw,bw):
        pins = dict(zip(A,a))
        pins.update(zip(B,b))
        if not s.solve(assumptions=[lit(v,c) for v,c in sorted(pins.items())]):
            continue
        accepted += 1
        g = tuple(next(c for c in range(4) if lit(v,c) in setmodel)
                  for setmodel in [set(s.get_model())] for v in range(35))
        pairs = sum(1 << (32*i+j) for i in ds[a] for j in ds[b])
        if pairs:
            rects.append((pairs,a,b,g))
print("normalized labeled rim pairs:",len(aw)*len(bw),
      "extend using frame neighbors alone:",accepted)
todo = (1<<1024)-1
cover = []
while todo and rects:
    p,a,b,g = max(rects,key=lambda r:(todo&r[0]).bit_count())
    new = p & todo
    if not new:
        break
    cover.append((a,b,g,new))
    todo ^= new
print("ordered diagonal pairs covered:",1024-todo.bit_count(),
      "out of 1024; greedy exterior witnesses:",len(cover))
if todo:
    print("first misses:",[(i//32,i%32) for i in range(1024) if todo>>i&1][:25])

@lru_cache(None)
def extension(d,w,guards):
    bare,q = min(tables[d][w].items())
    c = w+q
    m = list(bare)
    inserts = []
    for i,f in enumerate(capfaces(d)):
        cs = mask(c[v] for v in f)
        assert cs.bit_count() == 3
        if guards>>i&1:
            h = (15^cs).bit_length()-1
            inserts.append((f,h))
            for v in f:
                if v < 5:
                    m[v] |= 1<<h
    return q,tuple(m),tuple(inserts)

def verify(g,a,b,i,j,ga,gb):
    finalfaces = list(faces)
    colors = list(g)
    union = [mask(g[u] for u in ns) for ns in frame]
    for r,w,d,guards in [(A,a,i,ga),(B,b,j,gb)]:
        assert tuple(g[v] for v in r) == w
        q,m,added = extension(d,w,guards)
        ids = r+tuple(range(len(colors),len(colors)+6))
        colors.extend(q)
        for k,v in enumerate(r):
            union[v] |= m[k]
        insert = dict(added)
        for f in capfaces(d):
            u,v,z = [ids[k] for k in f]
            if f not in insert:
                finalfaces.append((u,v,z))
            else:
                h = len(colors)
                colors.append(insert[f])
                finalfaces.extend([(u,v,h),(v,z,h),(z,u,h)])
    adj = adjacency(len(colors),finalfaces)
    seen = [mask(colors[u] for u in ns) for ns in adj]
    assert seen[:35] == union
    assert all(m.bit_count() >= min(3,len(ns)) for m,ns in zip(seen,adj))
    assert len(finalfaces) == 2*len(colors)-2-20
    return dict(sorted(Counter(m.bit_count() for m in seen).items()))

for ix,(a,b,g,new) in enumerate(cover):
    for k in range(1024):
        if new>>k&1:
            i,j = divmod(k,32)
            bare = verify(g,a,b,i,j,0,0)
            full = verify(g,a,b,i,j,32767,32767)
    if ix < 12:
        print("exterior",ix, "rows y=0..4",
              "/".join("".join(map(str,g[t:t+7])) for t in range(0,35,7)),
              "rims",a,b,"diagonal supports",
              *(hex(sum(1<<d for d in ds[w])) for w in (a,b)),
              "new pairs",new.bit_count())
    if ix == 0:
        k = (new & -new).bit_length()-1
        i,j = divmod(k,32)
        print("example diagonals",i,j,"inner rims then hubs",
              extension(i,a,0)[0],extension(j,b,0)[0],
              "open-neighborhood size histograms (bare, all guards)",
              verify(g,a,b,i,j,0,0),verify(g,a,b,i,j,32767,32767))
print("verified ordered specifications with mandatory wheel guards:",
      (1024-todo.bit_count())*2**20,
      "; allowing arbitrary wheel guards as well:",(1024-todo.bit_count())*2**30)
```
