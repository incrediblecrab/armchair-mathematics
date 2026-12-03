```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

outer = (0,2,8,3)
holes = ((0,1,7,3),(1,4,8,7))
faces = ((0,1,6),(0,2,4),(0,4,6),(1,4,6),(2,4,8),(3,5,7),(3,5,8),(5,7,8))
adj = [set() for _ in range(9)]
for f in (*faces,*holes,outer):
    for a,b in zip(f,f[1:]+f[:1]):
        adj[a].add(b)
        adj[b].add(a)
assert adj[2] == {0,4,8}
def mask(colors):
    return sum(1<<c for c in set(colors))

# Independent fixed-host check: five rainbow cells, one alternating cell.
host = tuple(map(int,"01231320132"))
path = list(range(5))
cells = []
for new,i in enumerate((1,2,3,1,2,1),5):
    cells.append((path[i-1],path[i],path[i+1],new))
    path[i] = new
print("host cell words",[''.join(str(host[v]) for v in h) for h in cells])
assert all(any(v in h for j,h in enumerate(cells) if j!=1) for v in cells[1])

specs = tuple(product(range(2),(2,3),(3,0,1,2)))
pairs = tuple(product(specs,repeat=2))
@lru_cache(None)
def extensions(h,w,s):
    rot,n,g = s
    p,x,q,y = ((rot+t)%4 for t in range(4))
    path = (x,*range(4,n+3),y)
    triangles = [(v,a,b) for v in (p,q) for a,b in zip(path,path[1:])]
    nb = [set() for _ in range(n+3)]
    for f in triangles:
        for a,b in combinations(f,2):
            nb[a].add(b)
            nb[b].add(a)
    out = set()
    for mid in product(range(4),repeat=n-1):
        col = w+mid
        m = [mask(col[z] for z in ns) for ns in nb]
        for j,f in enumerate(triangles):
            if (g>>(j//n))&1:
                fm = mask(col[z] for z in f)
                if fm.bit_count()!=3:
                    break
                for z in f:
                    m[z] |= 15^fm
        else:
            if all(m[z].bit_count()>=min(3,len(nb[z])) for z in range(4,n+3)):
                out.add(sum(m[k]<<(4*v) for k,v in enumerate(h)))
    return tuple(sorted(out))

def small_cover(cover):
    # Discard globally dominated rows, then minimize the remaining set exactly.
    cols = (1<<len(pairs))-1
    used = 0
    for b in cover.values():
        used |= b
    if used != cols:
        return None
    reps = {}
    for w,b in sorted(cover.items()):
        if b:
            reps.setdefault(b,w)
    bits = sorted(reps,key=int.bit_count,reverse=True)
    keep = []
    for b in bits:
        if not any((a&b)==b for a in keep):
            keep.append(b)
    clauses = [[i for i,b in enumerate(keep,1) if b>>j&1] for j in range(len(pairs))]
    for k in range(1,len(keep)+1):
        card = CardEnc.atmost(lits=list(range(1,len(keep)+1)),bound=k,
                              encoding=EncType.seqcounter)
        with Solver(bootstrap_with=clauses+card.clauses) as S:
            if S.solve():
                on = set(S.get_model())
                result = [reps[b] for i,b in enumerate(keep,1) if i in on]
                union = 0
                for w in result:
                    union |= cover[w]
                assert union==cols
                return result

for shape in ("0123","0101"):
    rw = tuple(map(int,shape))
    interior = (1,4,5,6,7)
    required = tuple(v for v in range(9) if shape=="0123" or v!=2)
    strong_cover, weak_cover = {}, {}
    can = Counter()
    best = [0]*len(pairs)
    for inside in product(range(4),repeat=5):
        c = dict(zip(outer,rw))
        c.update(zip(interior,inside))
        c = tuple(c[v] for v in range(9))
        if any(len({c[z] for z in adj[v]})<3 for v in (5,6)):
            continue
        base = sum(mask(c[z] for z in ns)<<(4*v) for v,ns in enumerate(adj))
        options = [{s:extensions(h,tuple(c[z] for z in h),s) for s in specs} for h in holes]
        key = ''.join(map(str,c))
        hi = lo = 0
        for j,(s,t) in enumerate(pairs):
            kmax = -1
            for l in options[0][s]:
                for r in options[1][t]:
                    m = base|l|r
                    if any(((m>>(4*v))&15).bit_count()<3 for v in interior):
                        continue
                    kmax = max(kmax,sum(((m>>(4*v))&15).bit_count()>=3 for v in outer))
                    if kmax == len(required)-5:
                        break
                if kmax == len(required)-5:
                    break
            if kmax>=0:
                lo |= 1<<j
                best[j] = max(best[j],kmax)
            if kmax==len(required)-5:
                hi |= 1<<j
                can[j] += 1
        strong_cover[key] = hi
        weak_cover[key] = lo
    print(shape,"best number of locally satisfied corners per variant",dict(sorted(Counter(best).items())),
          "variants attaining target",len(can),"of",len(pairs))
    lib = small_cover(strong_cover)
    data = strong_cover
    if lib is None:
        lib = small_cover(weak_cover)
        data = weak_cover
        print("library below is for noncorners only")
    print("minimum frame library",lib)
    if lib is not None:
        print("geometries supported by each frame (of 256)",[data[w].bit_count() for w in lib])
```
