```python
from itertools import combinations as comb, combinations_with_replacement as cwr, product
from collections import Counter
from functools import lru_cache

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def mask(it):
    return sum(1 << i for i in it)

def adj(V):
    return [mask(j for j,w in enumerate(V) if not v&w) for v in V]

def pathcounts(A, k):
    counts = [0]*k
    def walk(v, allowed, n):
        counts[n-1] += 1
        if n < k:
            for w in bits(allowed & A[v]):
                walk(w, allowed & ~A[v], n+1)
    for v in range(len(A)):
        walk(v, ((1 << len(A))-1) ^ (1 << v), 1)
    return counts

def has_p6(V):
    A = adj(V)
    def walk(v, allowed, n):
        choices = A[v] & allowed
        if n == 5:
            return bool(choices)
        return any(walk(w, allowed & ~A[v], n+1) for w in bits(choices))
    return any(walk(i, ((1<<len(V))-1) ^ (1<<i), 1) for i in range(len(V)))

@lru_cache(None)
def maps(m):
    return [[mask((d*i+s)%m for i in bits(x)) for x in range(1<<m)]
            for d in (-1,1) for s in range(m)]

def orbit(key, m):
    a,b,w = key
    for f in maps(m):
        u,v = sorted(tuple(sorted(f[x] for x in side)) for side in (a,b))
        yield u,v,tuple(sorted(f[x] for x in w))

def enum(m):
    full = (1<<m)-1
    I = [x for x in range(full+1) if not x & (((x<<1)&full)|(x>>(m-1)))]
    sides = [s for s in cwr(I,3) if s[0]|s[1]|s[2]==full and not s[0]&s[1]&s[2]]
    @lru_cache(None)
    def part(x):
        if not x: return [()]
        return [(z,)+t for z in I if z&(x&-x) and z&x==z for t in part(x^z)]
    missing_edges = [(1<<i)|(1<<j) for i,j in comb(range(m),2) if 1<j-i<m-1]
    seen = set()
    for a,b in cwr(sides,2):
        ab = a+b
        ds = [sum(x>>i&1 for x in ab) for i in range(m)]
        if max(ds)>3: continue
        for w in part(mask(i for i,d in enumerate(ds) if d==2)):
            key = a,b,tuple(sorted(w))
            if key in seen: continue
            cols = ab+w
            if not all(any(x&p==p for x in cols) for p in missing_edges): continue
            ring = [mask(j for j,x in enumerate(cols) if x>>i&1) for i in range(m)]
            if len(set(ring))<m: continue
            orb = list(orbit(key,m))
            seen.update(orb)
            u,v,z = min(orb)
            yield (7,56)+tuple(mask(j for j,x in enumerate(u+v+z) if x>>i&1)
                               for i in range(m))

T = [s for m in (4,5,6) for s in sorted(enum(m))]
assert len(T)==102
# A fast exact subsearch: can the two original root vertices be opposite-side
# members of a witnessing K2,2 for each cycle edge? Give each added triple
# access to the old alphabet and two fresh symbols.
@lru_cache(None)
def triples(q):
    return tuple(map(mask,comb(range(q),3)))

pending = []
stats = Counter()
for h,s in enumerate(T):
    q = max(s).bit_length()
    for i,j in comb(range(len(s)),2):
        if s[i]&s[j]: continue
        if i==0:
            assert j==1
            stats["root (own type)"] += 1
            continue
        pool = [v for v in triples(q+2) if v&s[i] and v&s[j]]
        X = [v for v in pool if v!=7 and v&7 and not v&56]
        Y = [v for v in pool if v!=56 and v&56 and not v&7]
        ok = False
        for x,y in product(X,Y):
            if x&y: continue
            U = tuple(dict.fromkeys((*s,x,y)))
            if not has_p6(U):
                assert set(adj((7,56,x,y))) == {5,10}
                stats["C4 with original root vertices"] += 1
                ok = True
                break
        if not ok: pending.append((h,i,j))
print("rooted types:", Counter(len(s)-2 for s in T))
print("edge supports:", stats, "remaining:", len(pending),
      "by cycle order:", Counter(len(T[h])-2 for h,i,j in pending), flush=True)

# Explicit ten-label realization of a six-cycle with two false twins per vertex.
# Opposite parity classes use different tag sets; one tag occurs only once.
V = [mask((side,2+i,(9 if (side,i,t)==(0,0,0) else 5+2*side+t)))
     for side in range(2) for i in range(3) for t in range(2)]
A = adj(V)
F = (1<<len(V))-1
print("test graph:", V, "oriented induced paths:", pathcounts(A,6))
hist = Counter()
for i,j in comb(range(len(V)),2):
    if not (A[i]>>j&1): continue
    rem = F & ~(A[i]|A[j]|1<<i|1<<j)
    holes = sum(all((A[v]&mask(S)).bit_count()==2 for v in S)
                for S in comb(bits(rem),4))
    hist[rem.bit_count(),holes] += 1
print("edges by (residual order, induced C4 count):",hist)
reach = 1
while (z := reach | mask(j for j in range(len(V)) if A[j]&reach)) != reach:
    reach = z
assert reach == F
N = [a|1<<i for i,a in enumerate(A)]
def game(k):
    C = list(cwr(range(len(V)),k))
    D = {c:F & ~__import__('functools').reduce(int.__or__,(N[i] for i in c),0) for c in C}
    moves = {c:{tuple(sorted(d)) for d in product(*(bits(N[i]) for i in c))} for c in C}
    trace = []
    while True:
        trace.append((sum(x.bit_count() for x in D.values()),sum(bool(x) for x in D.values())))
        reply = {c:mask(r for r in range(len(V)) if N[r]&s) for c,s in D.items()}
        E = {c:__import__('functools').reduce(int.__and__,(reply[d] for d in moves[c]),D[c]) for c in C}
        if E==D: return len(C),trace
        D=E
for k in (1,2,3):
    print("unrestricted game", k, game(k))
```
