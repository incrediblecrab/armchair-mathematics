```python
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import defaultdict

# Four-row strips. The middle square of EVERY panel has a guard stacked
# in each of its two triangles. All other triangular faces may be marked
# independently. Only the top and bottom vertices need seen-color masks.
ps = list(permutations(range(4)))
pm = [[sum(1 << p[i] for i in range(4) if m >> i & 1) for m in range(16)]
      for p in ps]
L, R = (0,1,2,3), (4,5,6,7)

@lru_cache(None)
def assignments(n):
    if not n:
        return [()]
    return [t+(x,) for t in assignments(n-1)
            for x in range(min(4, max(t, default=-1)+2))]

@lru_cache(None)
def orient(c):
    im = [tuple(p[x] for x in c) for p in ps]
    z = min(im)
    return z, tuple(i for i,t in enumerate(im) if t == z)

@lru_cache(None)
def prof(c, a, b, d, e):
    z, ii = orient(c)
    return (z, min((pm[i][a],pm[i][b]) for i in ii), (d,e))

def profiles(n, faces, sides, extra=(), required=0):
    adj = [set() for _ in range(n)]
    for a,b in list(extra)+[e for f in faces for e in combinations(f,2)]:
        adj[a].add(b)
        adj[b].add(a)
    for s in sides:
        assert all(b in adj[a] for a,b in zip(s,s[1:]))
    inside = set(range(n)).difference(*sides)
    ans = {w:set() for w in range(1<<len(faces)) if w & required == required}
    for c in assignments(n):
        miss = [15 ^ ((1<<c[a]) | (1<<c[b]) | (1<<c[e])) for a,b,e in faces]
        legal = sum(1<<i for i,m in enumerate(miss) if m.bit_count()==1)
        if legal & required != required:
            continue
        base = [sum(1<<x for x in {c[u] for u in row}) for row in adj]
        free = legal ^ required
        sub = free
        while True:
            w = sub | required
            m = base.copy()
            d = list(map(len,adj))
            for i,f in enumerate(faces):
                if w >> i & 1:
                    for v in f:
                        m[v] |= miss[i]
                        d[v] += 1
            if all(m[v].bit_count() >= min(3,d[v]) for v in inside):
                if required:
                    assert all(m[v].bit_count() >= 3 for s in sides for v in s[1:-1])
                ans[w].add(tuple(prof(tuple(c[v] for v in s),
                                      15 if m[s[0]].bit_count()>=3 else m[s[0]],
                                      15 if m[s[-1]].bit_count()>=3 else m[s[-1]],
                                      min(2,d[s[0]]-1), min(2,d[s[-1]]-1))
                                 for s in sides))
            if not sub:
                break
            sub = (sub-1) & free
    return ans

caps = {}
def addcaps(name,n,faces,side=L,extra=()):
    for w,rel in profiles(n,faces,(side,),extra).items():
        caps[name,w] = {a for a, in rel}

addcaps("open",4,[],extra=list(zip(L,L[1:])))
addcaps("fan",5,[(i,i+1,4) for i in range(3)])
# Polygon vertex order 0,...,n-1, with 0,1,2,3 along the interface.
@lru_cache(None)
def triang(i,j):
    if j-i<2:
        return [()]
    return [a+b+((i,k,j),) for k in range(i+1,j)
            for a in triang(i,k) for b in triang(k,j)]
for n in (4,5,6):
    for j,f in enumerate(triang(0,n-1)):
        addcaps(("polygon",n,j),n,f)
    addcaps(("wheel",n),n+1,[(i,(i+1)%n,n) for i in range(n)])
of = [f for f in product((0,3),(1,4),(2,5)) if not (0 in f and 1 in f)]
cycle = (0,2,1,5)
for j in range(4):
    addcaps(("oct-edge",j),6,of,cycle[j:]+cycle[:j])

tiles = {}
for diag in product(range(2),repeat=3):
    f = []
    for i,bit in enumerate(diag):
        a,b,c,e = i,i+4,i+5,i+1
        f += [(a,b,e),(b,c,e)] if bit else [(a,b,c),(a,c,e)]
    for w,rel in profiles(8,f,(L,R),required=12).items():
        tiles[diag,w] = rel

P = sorted(set.union(*caps.values()) | {s for rel in tiles.values() for ab in rel for s in ab})
idx = {s:i for i,s in enumerate(P)}
def bits(states):
    return sum(1 << idx[v] for v in states)
def inds(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def apply(rows,x):
    y = 0
    for i in inds(x):
        y |= rows[i]
    return y
groups = defaultdict(list)
for j,(c,m,d) in enumerate(P):
    groups[c].append(j)
joins = []
for c,(a,b),(d,e) in P:
    x = 0
    for j in groups[c]:
        _,(u,v),(q,r) = P[j]
        if any((a | pm[i][u]).bit_count() >= min(3,1+d+q) and
               (b | pm[i][v]).bit_count() >= min(3,1+e+r) for i in orient(c)[1]):
            x |= 1<<j
    joins.append(x)
cb = {k:bits(s) for k,s in caps.items()}
starts = {x:k for k,x in cb.items()}
accept = {sum(1<<i for i,t in enumerate(joins) if t & x):k for x,k in starts.items()}
ops = {}
for k,rel in tiles.items():
    rows = [0]*len(P)
    for a,b in rel:
        rows[idx[a]] |= 1<<idx[b]
    ops[tuple(apply(rows,t) for t in joins)] = k

print("cap instances, ordered cap pairs, distinct starts/acceptance vectors:",
      len(cb),len(cb)**2,len(starts),len(accept))
print("panels, distinct operators, half-profiles, min/max panel orbit pairs:",
      len(tiles),len(ops),len(P),min(map(len,tiles.values())),max(map(len,tiles.values())),flush=True)

def check(x,path):
    for b,k in accept.items():
        if not x & b:
            print("DISJOINT",path,k,"sizes",x.bit_count(),b.bit_count(),flush=True)
            raise SystemExit
def minimal(D):
    out = {}
    for x in sorted(D,key=int.bit_count):
        if not any((t & x)==t for t in out):
            out[x] = D[x]
    return out

first = {}
for x,k in starts.items():
    for rows,tile in ops.items():
        y = apply(rows,x)
        if y not in first:
            first[y] = (k,(tile,))
            check(y,first[y])
pool = minimal(first)
print("length one: distinct forward sets / inclusion-minimal",len(first),len(pool),flush=True)
for step in range(2,19):
    D = dict(pool)
    for x,(k,word) in pool.items():
        for rows,tile in ops.items():
            y = apply(rows,x)
            if y not in D:
                D[y] = (k,word+(tile,))
                check(y,D[y])
    new = minimal(D)
    print("depth, antichain, min forward size, min right intersection:",
          step,len(new),min(x.bit_count() for x in new),
          min((x & a).bit_count() for x in new for a in accept),flush=True)
    if new.keys()==pool.keys():
        assert all(any(x & t == t for t in pool) for x in first)
        assert all(any(x & t == t for t in pool) for x in D)
        print("INDUCTIVE CLOSURE: all nonempty four-row marked panel words and ordered cap pairs")
        break
    pool = new
```
