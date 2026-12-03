```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
from math import prod

outer = (0, 2, 8, 3)
holes = ((0, 1, 7, 3), (1, 4, 8, 7))
tri = ((0,1,6),(0,2,4),(0,4,6),(1,4,6),
       (2,4,8),(3,5,7),(3,5,8),(5,7,8))
N = [set() for _ in range(9)]
for face in (*tri, *holes, outer):
    for u,v in zip(face, face[1:]+face[:1]):
        N[u].add(v)
        N[v].add(u)
assert N[5] == {3,7,8} and N[6] == {0,1,4}
slots = outer + (1,4,7)
shift = {v:4*i for i,v in enumerate(slots)}
def mask(xs):
    a = 0
    for x in xs:
        a |= 1 << x
    return a
sat = [15 if i.bit_count() >= 3 else i for i in range(16)]
sat4 = [sum(sat[(x>>(4*i))&15]<<(4*i) for i in range(4)) for x in range(65536)]
ok3 = [all(((x>>(4*i))&15).bit_count() >= 3 for i in range(3)) for x in range(4096)]

frames = []
for c3,c7,c8 in permutations(range(4),3):
    for c2,c5,c6 in product(range(4), repeat=3):
        c = (0,1,c2,c3,2,c5,c6,c7,c8)  # 014 rainbow by star 6; fixes color names
        base = sum(mask(c[z] for z in N[v]) << shift[v] for v in slots)
        word = tuple(c[v] for v in outer)
        rims = [tuple(c[v] for v in h) for h in holes]
        frames.append((word,base,*rims))

# A guarded triangle must be rainbow. Giving its guard the missing color
# satisfies all its corners simultaneously and changes no other old star.
# Thus this guard normalization preserves existence under every exterior join.
@lru_cache(None)
def hole_options(h, rimword, spec):
    rot, length, sides = spec
    idx = [(rot+i)%4 for i in range(4)]
    p,x,q,y = idx
    path = (x, *range(4, 4+length-1), y)
    faces = [(pole,a,b) for pole in (p,q) for a,b in zip(path,path[1:])]
    guarded = [f for k,f in enumerate(faces) if sides & (1<<(k//length))]
    adj = [set() for _ in range(length+3)]
    for f in faces:
        for a,b in combinations(f,2):
            adj[a].add(b)
            adj[b].add(a)
    out = set()
    for mid in product(range(4), repeat=length-1):
        col = rimword + mid
        if any(len({col[v] for v in f}) != 3 for f in guarded):
            continue
        m = [mask(col[z] for z in ns) for ns in adj]
        for f in guarded:
            missing = 15 ^ mask(col[z] for z in f)
            for v in f:
                m[v] |= missing
        if all(m[v].bit_count() >= min(3,len(adj[v])) for v in range(4,len(m))):
            out.add(sum(sat[m[i]] << shift[h[i]] for i in range(4)))
    return tuple(sorted(out))

P = tuple(permutations(range(4)))
PM = {p:tuple(mask(p[i] for i in range(4) if x>>i&1) for x in range(16)) for p in P}
def norm(w):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in w)
@lru_cache(None)
def renamings(w):
    n = norm(w)
    return n, tuple(PM[p] for p in P if tuple(p[x] for x in w)==n)
@lru_cache(None)
def canon(w,m):
    n, maps = renamings(w)
    return n, min(tuple(t[x] for x in m) for t in maps)
@lru_cache(None)
def canon_packed(w,x):
    return canon(w,tuple((x>>(4*i))&15 for i in range(4)))
orders = tuple(tuple((a+d*i)%4 for i in range(4)) for a in range(4) for d in (1,-1))
@lru_cache(None)
def turn(row,order):
    w,m = row
    return canon(tuple(w[i] for i in order),tuple(m[i] for i in order))

specs = tuple((r,n,g) for g in (3,0,1,2) for r in range(2) for n in (2,3))
opts = [{s:{w:hole_options(h,w,s) for w in {f[2+j] for f in frames}}
         for s in specs} for j,h in enumerate(holes)]
registry = {}
freq = [Counter(), Counter()]  # fully guarded; all side choices
for s,t in product(specs,repeat=2):
    rows = set()
    L,R = opts[0][s],opts[1][t]
    for w,b,x,y in frames:
        for l in L[x]:
            a = b|l
            for r in R[y]:
                z = a|r
                if ok3[z>>16]:
                    rows.add((w,sat4[z&65535]))
    canonrows = {canon_packed(w,m) for w,m in rows}
    for o in orders:
        table = frozenset(turn(row,o) for row in canonrows)
        tid = registry.setdefault(table,len(registry))
        freq[1][tid] += 1
        if s[2]==t[2]==3:
            freq[0][tid] += 1

path = list(range(5))
cells = []
for v,i in enumerate((1,2,3,1,2,1),5):
    cells.append((path[i-1],path[i],path[i+1],v))
    path[i] = v
exclusive = [tuple(j for j,v in enumerate(h) if sum(v in k for k in cells)==1)
             for h in cells]
print("cells", cells, "exclusive local positions",exclusive)
print("variants/classes full and all",[(sum(f.values()),len(f)) for f in freq],flush=True)

# Exact host projections with precisely one nonrainbow cell. These give
# positive certificates only; failure here is NOT an unrestricted rejection.
templates = []
for target in range(6):
    T = {}
    def rec(c):
        k = len(c)
        if k == 11:
            w = norm(tuple(c[v] for v in cells[target]))
            T.setdefault(w,c)
            return
        for a in range(min(4,max(c,default=-1)+2)):
            d = c+(a,)
            if k >= 5:
                rainbow = len({d[v] for v in cells[k-5]})==4
                if rainbow == (k-5==target):
                    continue
            rec(d)
    rec(())
    templates.append(T)
print("attainable defect words",[[ ''.join(map(str,w)) for w in sorted(T)] for T in templates])

D = (0,1,2,3)
done = (15,)*4
for label,f in zip(("fully guarded","all guard choices"),freq):
    universe = sum(f.values())
    strong = sum(f[i] for tab,i in registry.items() if (D,done) in tab and i in f)
    print(label,"strong rainbow variants",strong,"/",universe)
    for repair in (False,True):
        bad = []
        universal = []
        for j,T in enumerate(templates):
            counts = Counter()
            hit = 0
            must = exclusive[j] if repair else range(4)
            for tab,i in registry.items():
                if i not in f:
                    continue
                words = {w for w,m in tab if w in T and all(m[k]==15 for k in must)}
                hit += f[i]*bool(words)
                for w in words:
                    counts[w] += f[i]
            bad.append(universe-hit)
            universal.append([''.join(map(str,w)) for w in sorted(T) if counts[w]==universe])
        print("allow shared-corner repair",repair,"ineligible local variants",bad,
              "universal defect words",universal)
        if strong==universe:
            print("certified layouts",universe**6-prod(bad),"of",universe**6,flush=True)
for j,T in enumerate(templates):
    print("position",j,"host witnesses",{''.join(map(str,w)):''.join(map(str,c)) for w,c in sorted(T.items())})
```
