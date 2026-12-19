```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter

@lru_cache(None)
def triang(lo, hi):
    if hi <= lo + 1:
        return ((),)
    return tuple(l+r+((lo,j,hi),) for j in range(lo+1,hi)
                 for l in triang(lo,j) for r in triang(j,hi))

D = triang(0,5)
C = range(4)
S = [(u,q,b,p) for u in (1,2,3) for q in C if q != u
     for b in C if b != q for p in range(1,16) if not p & (1 | (1<<u))]
num = {s:i for i,s in enumerate(S)}
N = len(S)
anchors = [i for i,s in enumerate(S) if s[0] == 1]

# T[direction,diagonal,required mask]: the mask concerns colors 2 and 3
# actually seen by the hub on this transition. Color 1 occurs at the cut.
T = [[[ [0]*N for req in range(4)] for d in D] for rev in range(2)]
for d,tris in enumerate(D):
    faces = ((6,0,1),(6,1,2)) + tris
    nb = [set() for _ in range(7)]
    for face in faces:
        for i,j in combinations(face,2):
            nb[i].add(j); nb[j].add(i)
    for rim in product(C,repeat=6):
        u,m,v,r,a,q = rim
        c = rim+(0,)
        if any(len({c[t] for t in f}) != 3 for f in faces):
            continue
        if len({c[t] for t in nb[1]}) < 3:
            continue
        def portmask(k):
            return sum(1<<z for z in {c[t] for t in nb[k]} if z)
        f,p = portmask(0),portmask(2)
        h = sum(1<<(z-2) for z in {u,m,v} if z in (2,3))
        for b,e in product(C,repeat=2):
            if b in (q,a) or e in (r,a,b):
                continue
            j = num[v,r,e,p]
            for z in (1<<t for t in C if t not in (0,u)):
                assert z & (14^(1<<u))
            for incoming in (z for z in range(1,16) if (u,q,b,z) in num):
                if (f|incoming).bit_count() < 2:
                    continue
                i = num[u,q,b,incoming]
                for req in range(4):
                    if h & req == req:
                        T[0][d][req][i] |= 1<<j
                        T[1][d][req][j] |= 1<<i

@lru_cache(maxsize=262144)
def image(states,rev,d,req):
    result = 0
    rows = T[rev][d][req]
    while states:
        z = states & -states
        result |= rows[z.bit_length()-1]
        states ^= z
    return result

def advance(row,rev,d):
    a,x,y,g = row
    def I(states,req): return image(states,rev,d,req)
    return (I(a,0), I(x,0)|I(a,1), I(y,0)|I(a,2),
            I(g,0)|I(x,2)|I(y,1)|I(a,3))

# Bit (i*N+j) records reachability on one walk from/to anchor i at
# middle state j. The four bitsets have requirements {},{2},{3},{2,3}.
def blocks(rev,maxlen):
    result = {}
    def go(w,rows):
        if w:
            result[w] = tuple(sum(row[t] << (N*i) for i,row in enumerate(rows))
                              for t in range(4))
        if len(w) < maxlen:
            for d in range(14):
                word = (d,)+w if rev else w+(d,)
                go(word, [advance(row,rev,d) for row in rows])
    go((),[(1<<i,0,0,0) for i in anchors])
    return result

L = blocks(0,2)
R = blocks(1,3)
for n in (3,4,5):
    split = n//2
    rejects = Counter()
    count = 0
    for w in product(range(14),repeat=n):
        a,x,y,g = L[w[:split]]
        A,X,Y,G = R[w[split:]]
        if (g&A) or (a&G) or (x&Y) or (y&X):
            count += 1
        else:
            rot = min(w[i:]+w[:i] for i in range(n))
            rejects[rot] += 1
    print("circumference",n,"labeled words",14**n,
          "strong witnesses",count,"strong misses",sum(rejects.values()),
          "miss rotation classes",len(rejects),
          "first classes",list(rejects.items())[:40],flush=True)

# Recompute the eventual all-word certificate with exact hub-mask
# accounting. Start with a guaranteed incoming color 2 at U; permit a
# superset on return. Componentwise inclusion is preserved by advance.
start = num[1,2,0,4]
accept = sum(1<<i for i,(u,q,b,p) in enumerate(S)
             if (u,q,b)==(1,2,0) and p&4)
F = frozenset({(1<<start,0,0,0)})
seen = {F:0}
for n in range(1,17):
    raw = {advance(row,0,d) for row in F for d in range(14)}
    mins = []
    for row in sorted(raw,key=lambda r:sum(z.bit_count() for z in r)):
        if not any(all((a&b)==a for a,b in zip(s,row)) for s in mins):
            mins.append(row)
    F = frozenset(mins)
    print("anchored layer",n,"minimal tuples",len(F),"rejecting",
          sum(not(g&accept) for a,x,y,g in F),flush=True)
    if F in seen:
        print("identical to layer",seen[F],"stable frontier (hex bitsets)",
              [tuple(hex(z) for z in row) for row in sorted(F)],flush=True)
        break
    seen[F] = n
```
