```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from functools import reduce
from operator import xor
from math import comb

# Exhaust the same mask triples, using symmetries only to reduce repeated tests.
M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
inv = (0,1,3,2)
def first(p):
    return next((a for a in p if a), 0)
def norm(p):
    return tuple(M[inv[first(p)]][a] for a in p)
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

P = [p for p in product(range(4), repeat=5)
     if first(p) == 1 and sum(map(bool,p)) % 2 == 0]
idx = {p:i for i,p in enumerate(P)}
def mask(f):
    return sum(1 << i for i,p in enumerate(P) if f(p))
D = [mask(lambda p: p[i] != 0) for i in range(5)]
off = [0]
for i,j in combinations(range(5), 2):
    for a in (1,2,3):
        def trace(p):
            z = M[a][M[p[i]][M[p[j]][p[j]]]]
            return z ^ M[z][z]
        off.append(mask(trace))
full = (1 << len(P))-1
pool = sorted({full ^ e ^ reduce(xor,(D[i] for i in bits(d)),0)
               for d in range(32) for e in off})
n = len(pool)
assert (len(P), n) == (165,496)
ind = {s:i for i,s in enumerate(pool)}

def move(s,perm):
    return sum(1 << perm[i] for i in bits(s))
actions = [lambda p: (p[1],p[0],*p[2:]),
           lambda p: p[1:]+p[:1],
           lambda p: (M[2][p[0]],*p[1:]),
           lambda p: tuple(M[a][a] for a in p)]
gp = [[idx[norm(f(p))] for p in P] for f in actions]
gm = [[ind[move(s,g)] for s in pool] for g in gp]
assert all(len(set(g)) == n for g in gm)

# Orbits of unordered pairs. Test every third mask at each orbit representative.
seen = bytearray(n*n)
reps = []
for a,b in combinations(range(n),2):
    key = a*n+b
    if seen[key]:
        continue
    orbit = [(a,b)]
    seen[key] = 1
    for u,v in orbit:
        for g in gm:
            i,j = g[u],g[v]
            if i > j:
                i,j = j,i
            k = i*n+j
            if not seen[k]:
                seen[k] = 1
                orbit.append((i,j))
    reps.append((a,b,len(orbit)))
assert sum(w for a,b,w in reps) == comb(n,2)
print("pair orbits, third-mask tests, total unordered triples:",
      len(reps),len(reps)*(n-2),comb(n,3),flush=True)

mons = list(combinations_with_replacement(range(5),3))
rows = [sum(M[M[p[i]][p[j]]][p[k]] << (2*h) for h,(i,j,k) in enumerate(mons))
        for p in P]
even = sum(1 << (2*j) for j in range(35))
def capped_rank(s):
    piv = {}
    for i in bits(s):
        y = rows[i]
        while y:
            j = (y.bit_length()-1)//2
            c = y >> (2*j)
            r = piv.get(j)
            if r is not None:
                y ^= r[c]
            else:
                u,v = y & even,(y >> 1) & even
                z = v | ((u ^ v) << 1)
                mm = (0,y,z,y^z)
                piv[j] = tuple(mm[M[t][inv[c]]] for t in range(4))
                if len(piv) == 17:
                    return 17
                break
    return len(piv)

cache = {}
weighted = Counter()
for a,b,w in reps:
    ab = pool[a] & pool[b]
    if ab.bit_count() < 22:
        continue
    for c,mc in enumerate(pool):
        if c == a or c == b:
            continue
        s = ab & mc
        q = s.bit_count()
        if q >= 22:
            if s not in cache:
                cache[s] = capped_rank(s)
            weighted[q,cache[s]] += w

# Each unordered triple was counted once for each of its three distinguished pairs.
assert all(w % 3 == 0 for w in weighted.values())
counts = {k:w//3 for k,w in weighted.items()}
print("eligible unordered triples:",sum(counts.values()))
print("low-rank triple counts by (points,rank):",
      sorted((k,w) for k,w in counts.items() if k[1] < 17),flush=True)

L = set()
for i,j in combinations(range(165),2):
    s = (1 << i) | (1 << j)
    for t in (1,2,3):
        k = idx.get(norm(tuple(u ^ M[t][v] for u,v in zip(P[i],P[j]))))
        if k is not None:
            s |= 1 << k
    if s.bit_count() >= 4:
        L.add(s)
assert len(L) == 297

# Expand only the low-rank intersection orbits, retaining a reproducible mask per orbit.
covered = set()
summ = []
for x,h in sorted(cache.items()):
    if h == 17 or x in covered:
        continue
    orb = [x]
    covered.add(x)
    for s in orb:
        for g in gp:
            t = move(s,g)
            if t not in covered:
                covered.add(t)
                orb.append(t)
    s = min(orb)
    flags = Counter((s & l).bit_count() for l in L)
    summ.append((hex(s),s.bit_count(),h,len(orb),flags[4],flags[5]))
print("distinct low-rank intersections:",len(covered))
print("orbit representatives (mask, points, rank, orbit size, 4-secants, 5-secants):",
      sorted(summ))
```
