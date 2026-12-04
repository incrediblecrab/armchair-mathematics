```python
from itertools import combinations, product
from collections import Counter
import os, pickle, tempfile

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def add(A, m):
    return tuple(x | (((m >> i) & 1) << len(A)) for i, x in enumerate(A)) + (m,)

def p6(A):
    def dfs(v, avail, k):
        ns = A[v] & avail
        if k == 5:
            return bool(ns)
        keep = avail & ~A[v] & ~(1 << v)
        return any(dfs(w, keep, k + 1) for w in bits(ns))
    return any(dfs(i, ((1 << len(A)) - 1) ^ (1 << i), 1) for i in range(len(A)))

def union(ms):
    ans = 0
    for m in ms:
        ans |= m
    return ans

def catalog(h):
    full = (1 << h) - 1
    base = add(add(tuple((1 << ((i-1) % h)) | (1 << ((i+1) % h))
                         for i in range(h)), 0), 1 << h)
    # (side, same-side anchor edge); opposite-side anchor edge is mandatory.
    def anchors(s,e):
        return (1 << (1-s)) | (e << s)
    opt = {m: [(s,e) for s,e in product(range(2),repeat=2)
               if not p6(add(base, m | (anchors(s,e) << h)))] for m in range(1,full+1)}
    masks = [m for m in opt if opt[m]]
    perms = [tuple(sum(1 << ((s*i+d) % h) for i in bits(m)) for m in range(full+1))
             for s in (-1,1) for d in range(h)]
    def covers(c, start, used):
        if used == full:
            if all(c <= tuple(sorted(p[m] for m in c)) for p in perms):
                yield c
            return
        for j in range(start,len(masks)):
            m = masks[j]
            if m & ~used and all(x & ~(m | union(c[:i]+c[i+1:])) for i,x in enumerate(c)):
                yield from covers(c+(m,),j+1,used|m)
    for c in covers((),0,0):
        q = len(c)
        pairs = list(combinations(range(q),2))
        stabilizer = {tuple(c.index(p[m]) for m in c) for p in perms if {p[m] for m in c} == set(c)}
        for ass in product(*(opt[m] for m in c)):
            equivalent = []
            for perm in stabilizer:
                for sw in range(2):
                    rel = [None]*q
                    for i,(s,e) in enumerate(ass):
                        rel[perm[i]] = (s^sw,e)
                    equivalent.append((tuple(rel),perm))
            if any(rel < ass for rel,perm in equivalent):
                continue
            autos = {perm for rel,perm in equivalent if rel == ass}
            optional = [(i,j) for i,j in pairs if ass[i][0] == ass[j][0]]
            for ee in range(1 << len(optional)):
                edges = {p for k,p in enumerate(optional) if ee >> k & 1}
                if any(sum(1 << optional.index(tuple(sorted((perm[i],perm[j]))))
                           for i,j in edges) < ee for perm in autos):
                    continue
                A = base
                for j,(s,e) in enumerate(ass):
                    m = c[j] | (anchors(s,e) << h)
                    for i in range(j):
                        if ass[i][0] != s or (i,j) in edges:
                            m |= 1 << (h+2+i)
                    A = add(A,m)
                if not p6(A):
                    sides = tuple((1 << (h+s)) | sum(1 << (h+2+i) for i in range(q)
                                                      if ass[i][0]==s) for s in range(2))
                    yield c,ass,ee,A,sides

def private_witness(h,A,sides):
    # A connector already has a private hole vertex relative to the named
    # biclique. An anchor on a nonsingleton side cannot use any named vertex.
    need = [s for s in range(2) if sides[s].bit_count()>1]
    full = (1 << h)-1
    order = sorted(range(full+1),key=lambda m:(min(m.bit_count(),h-m.bit_count()),m))
    cand = [[m | (1 << (h+s)) for m in order
             if not p6(add(A,m | (1 << (h+s))))] for s in need]
    if not all(cand):
        return None
    if len(need)==1:
        return (cand[0][0],)
    if not need:
        return ()
    for x in cand[0]:
        B = add(A,x)
        for y in cand[1]:
            for z in (y,y | (1 << len(A))):
                if not p6(add(B,z)):
                    return (x,z)
    return None

data = {}
for h in (4,5,6):
    rows = []
    counts, viable = Counter(), Counter()
    for c,ass,ee,A,sides in catalog(h):
        counts[len(c)] += 1
        w = private_witness(h,A,sides)
        if w is not None:
            viable[len(c)] += 1
        rows.append((c,ass,ee,A,sides,w))
    data[h] = rows
    print("C",h,"P6-free fully edged core orbits by cover size:",sorted(counts.items()),
          "admitting simultaneous necessary anchor-private witnesses:",sorted(viable.items()),
          flush=True)
    print(" largest viable example (cover, side/own-anchor flags, optional-edge bits, private masks):",
          next((c,ass,ee,w) for c,ass,ee,A,sides,w in reversed(rows)
               if w is not None and len(c)==max(viable)),flush=True)
with tempfile.NamedTemporaryFile(prefix="biclique-hole-catalog-",suffix=".pickle",delete=False) as f:
    pickle.dump(data,f)
    print("catalog cache:",f.name,os.path.getsize(f.name) if not f.flush() else None)
```
