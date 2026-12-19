```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def bm(vs):
    return sum(1 << v for v in set(vs))

# Graphs are tuples of earlier-neighbor masks. good(G) has bit m set
# iff adjoining one vertex of mask m preserves induced-P6-freeness.
bad = {}
for P in permutations(range(6)):
    if P[0] > P[-1]:
        continue
    e = 0
    m = 0
    for a,b in zip(P,P[1:]):
        i,j = sorted((a,b))
        if j == 5:
            m |= 1 << i
        else:
            e |= 1 << (j*(j-1)//2+i)
    bad.setdefault(e,set()).add(m)

@lru_cache(None)
def column(n,i):
    block = (1 << (1 << i))-1
    return (((1 << (1 << n))-1)//((1 << (2 << i))-1)) * (block << (1 << i))

@lru_cache(maxsize=60000)
def cube(n,on,off):
    a = (1 << (1 << n))-1
    for i in bits(on):
        a &= column(n,i)
    for i in bits(off):
        a &= ~column(n,i)
    return a

@lru_cache(None)
def quads(n):
    return [(f,bm(f),tuple(bm(f[j] for j in bits(i)) for i in range(16)))
            for f in combinations(range(n),4)]

def proj(m,f):
    return sum(((m >> v) & 1) << j for j,v in enumerate(f))

@lru_cache(maxsize=2048)
def good(G):
    if not G:
        return 1
    H,m = G[:-1],G[-1]
    n = len(H)
    g = good(H)
    z = [g,g]
    for f,s,sub in quads(n):
        e = sum(((H[b]>>a)&1) << (j*(j-1)//2+i)
                for j,b in enumerate(f) for i,a in enumerate(f[:j]))
        for w in bad.get(e | (proj(m,f)<<6), ()):
            req = sub[w&15]
            z[w>>4] &= ~cube(n,req,s^req)
    return z[0] | (z[1] << (1<<n))

@lru_cache(maxsize=2048)
def closed(G):
    N = [(1<<i)|m for i,m in enumerate(G)]
    for i,m in enumerate(G):
        for j in bits(m):
            N[j] |= 1<<i
    return tuple(N)

@lru_cache(maxsize=8192)
def turns(G,C):
    N = closed(G)
    ds = {tuple(sorted(d)) for d in product(*(bits(N[c]) for c in C))}
    return sorted(((bm(d),N[d[0]]|N[d[1]]|N[d[2]]) for d in ds),
                  key=lambda p:-p[1].bit_count())

def options(G,D,r):
    N = closed(G)
    covered = N[D[0]] | N[D[1]] | N[D[2]]
    for s in bits(N[r] & ~covered):
        yield G,s
    for m in bits(good(G) & cube(len(G),1<<r,bm(D))):
        yield G+(m,),len(G)

@lru_cache(maxsize=16000)
def one(G,C,r):
    N = closed(G)
    if any((N[c]>>r)&1 for c in C):
        return False
    g = good(G)
    for d,blocked in turns(G,C):
        if not (N[r] & ~blocked) and not (g & cube(len(G),1<<r,d)):
            return False
    return True

def key(D,r):
    return (tuple(sorted(D)),r)

cycle = tuple(range(6))
G0 = (0,1,2,4,8,17)
assert [m for m in bits(good(G0)) if m&32 and not m&7] == [40,56]

front = [(G0,cycle,(key((1,2,3),5),))]
start = monotonic()
for depth in range(1,4):
    new = []
    ct, sizes = Counter(), Counter()
    complete = True
    for G,F,req in front:
        if monotonic()-start > 185:
            complete = False
            break
        p,x,v,y,q,r = F
        rot,other = (p,x,v),(p,x,y)
        for H,s in options(G,rot,r):
            assert (closed(H)[s]>>y)&1
            for J,t in options(H,other,r):
                assert (closed(J)[t]>>v)&1
                ct["joint"] += 1
                ct["rotation_reused"] += s<len(G)
                ct["second_reused"] += t<len(H)
                ct["replies_adjacent"] += (closed(J)[s]>>t)&1
                F2 = (r,p,x,v,y,s)
                req2 = req+(key(rot,s),key(other,t))
                if all(one(J,C,a) for C,a in req2):
                    ct["all_W1_possible"] += 1
                    sizes[len(J)] += 1
                    new.append((J,F2,req2))
    print("depth",depth,"complete",complete,"parent histories",len(front),
          "counts",dict(ct),"kept by order",dict(sorted(sizes.items())),flush=True)
    if not complete or not new:
        break
    front = new
```

