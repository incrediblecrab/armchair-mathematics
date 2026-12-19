```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import json, os, tempfile

# Vertices 0..3 are leaves, 0 is the root, and 4 is the center.
E4 = tuple(combinations(range(4), 2))
def graph(n, edges):
    A = [0]*n
    for u,v in edges:
        A[u] |= 1<<v
        A[v] |= 1<<u
    return A

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

def has_p6(A):
    def extend(v, allowed, left):
        nb = A[v] & allowed
        if left == 1:
            return bool(nb)
        rest = allowed & ~(A[v] | (1<<v))
        return any(extend(w, rest, left-1) for w in bits(nb))
    full = (1<<len(A))-1
    return any(extend(v, full ^ (1<<v), 5) for v in range(len(A)))

def connected(A):
    seen = 1
    while True:
        t = seen
        for u in bits(seen):
            t |= A[u]
        if t == seen:
            return seen == (1<<len(A))-1
        seen = t

P4 = tuple(permutations(range(4)))
def renamed(A,p):
    return sum(1<<j for j,(u,v) in enumerate(E4) if A[p[u]] >> p[v] & 1)

roots = {}
for b in range(64):
    B = graph(4, [e for j,e in enumerate(E4) if b>>j&1])
    d = list(map(int.bit_count,B))
    if not connected(B) or d[0] != max(d):
        continue
    if b != min(renamed(B,p) for p in P4 if d[p[0]] == max(d)):
        continue
    roots[b] = (B, [p for p in P4 if p[0]==0 and renamed(B,p)==b])
assert len(roots)==6

# A forbidden one-vertex extension is exactly an embedding of the six-vertex
# path with five specified old vertices and the new vertex in the sixth slot.
bad5 = {}
for p in permutations(range(6)):
    key = sum(1<<j for j,(a,b) in enumerate(combinations(range(5),2))
              if abs(p[a]-p[b])==1)
    m = sum(1<<a for a in range(5) if abs(p[a]-p[5])==1)
    bad5.setdefault(key,set()).add(m)

@lru_cache(None)
def coord(n,j):
    half = 1<<j
    return (((1<<(1<<n))-1)//((1<<half)+1))<<half

@lru_cache(None)
def cube(n,I,m):
    r = (1<<(1<<n))-1
    for j,u in enumerate(I):
        r &= coord(n,u) if m>>j&1 else ~coord(n,u)
    return r

@lru_cache(None)
def subsets(n):
    return [(I,tuple(combinations(I,2))) for I in combinations(range(n),5)]

def extensions(A):
    n = len(A)
    ok = (1<<(1<<n))-1
    for I,edges in subsets(n):
        k = sum(((A[u]>>v)&1)<<j for j,(u,v) in enumerate(edges))
        for m in bad5.get(k,()):
            ok &= ~cube(n,I,m)
    return ok

def seed(b,h,rows):
    e = [pair for j,pair in enumerate(E4) if not b>>j&1]
    e += [(j,4) for j in range(4)]
    e += [(5+j,5+(j+1)%h) for j in range(h)]
    e += [(j,5+t) for j,row in enumerate(rows,1) for t in bits(row)]
    return graph(5+h,e)

assert has_p6(graph(6,[(i,i+1) for i in range(5)]))
assert not has_p6(graph(6,[(i,(i+1)%6) for i in range(6)]))

survivors = []
stats = []
private_seeds = []
for b,(B,aut) in roots.items():
    # An independent enumeration, allowing arbitrary edges among four
    # distinct private witnesses. No witness for the center is imposed.
    for f in range(64):
        W = graph(4,[e for j,e in enumerate(E4) if f>>j&1])
        if f != min(renamed(W,p) for p in aut):
            continue
        e = [pair for j,pair in enumerate(E4) if not b>>j&1]
        e += [(j,4) for j in range(4)] + [(j,j+5) for j in range(4)]
        e += [(5+u,5+v) for j,(u,v) in enumerate(E4) if f>>j&1]
        if not has_p6(graph(9,e)):
            private_seeds.append((b,f))

    for h in (4,5,6):
        full = (1<<h)-1
        covers = [x for x in range(full+1) if x==0 or all(
            x & ((1<<t)|(1<<((t+1)%h))) for t in range(h))]
        choices = [covers if B[0]>>j&1 else range(full+1) for j in (1,2,3)]
        dihedral = [[sum(((x>>((a+d*t)%h))&1)<<t for t in range(h))
                     for x in range(full+1)] for d in (1,-1) for a in range(h)]
        seen = set()
        raw = orbits = free = possible = 0
        for rows in product(*choices):
            if (rows[0]|rows[1]|rows[2]) != full:
                continue
            raw += 1
            if rows in seen:
                continue
            orbits += 1
            for p in aut:
                for tr in dihedral:
                    seen.add(tuple(tr[rows[p[j]-1]] for j in (1,2,3)))
            A = seed(b,h,rows)
            if has_p6(A):
                continue
            free += 1
            named = {A[t]&31 for t in range(5,len(A))}
            miss = [j for j in range(4) if 1<<j not in named]
            ok = extensions(A)
            opts = [ok & cube(len(A),tuple(range(5)),1<<j) for j in miss]
            if not all(opts):
                continue
            possible += 1
            survivors.append((b,h,rows))
        assert raw == len(seen)
        stats.append((b,h,raw,orbits,free,possible))

fd,path = tempfile.mkstemp(prefix="rooted_biclique_",suffix=".json")
with os.fdopen(fd,"w") as out:
    json.dump(dict(holes=survivors,private=private_seeds),out)
print("complement masks in edge order 01,02,03,12,13,23; root=0:")
print("b h labeled_contact_covers rooted_orbits P6free each_missing_private_individually_possible")
for row in stats:
    print(*row)
print("column totals:", *(sum(s[i] for s in stats) for i in range(2,6)))
print("9-vertex rooted private seeds by complement:", dict(Counter(b for b,f in private_seeds)))
print("enumeration data:",path)
```
