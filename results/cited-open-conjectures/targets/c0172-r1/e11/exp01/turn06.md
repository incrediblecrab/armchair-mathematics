```python
import itertools as I
from functools import lru_cache
from collections import Counter
import time

start = time.monotonic()

def canon(w):
    d = {}
    return tuple(d.setdefault(c,len(d)) for c in w)

def rows(k):
    return tuple(w for w in I.product(range(4),repeat=k) if w==canon(w)
                 and all(w[i]!=w[i-1] for i in range(k)))

def mask(xs):
    a = 0
    for x in xs:
        a |= 1<<x
    return a

@lru_cache(None)
def disks(k,n):
    if k==2:
        return ((),) if n==0 else ()
    out = []
    # The triangle at the distinguished boundary edge (0,k-1) either
    # splits the disk at a boundary vertex or exposes one interior vertex.
    for h in range(1,k-1):
        for i in range(n+1):
            left = disks(h+1,i)
            right = disks(k-h,n-i)
            if not left or not right:
                continue
            L = [tuple(tuple(x if x<=h else x+k-h-1 for x in f) for f in F) for F in left]
            R = [tuple(tuple(x+h if x<k-h else x+h+i for x in f) for f in F) for F in right]
            out.extend(((0,h,k-1),)+p+q for p in L for q in R)
    if n:
        for F in disks(k+1,n-1):
            if not any(0 in f and k-1 in f for f in F):
                out.append(((0,k-1,k),)+F)
    return tuple(out)

given = {6:[0x152ef98a,0x7bb42b90],
         7:[0x7ffffd62f7fc7b7aa977c35,0x74efdd7effdcf9fec7aa756]}
for k,examples in given.items():
    W = rows(k)
    ind = {w:i for i,w in enumerate(W)}
    full = (1<<len(W))-1
    def orbit(g):
        return {mask(ind[canon(tuple(w[(d*i+s)%k] for i in range(k)))]
                     for j,w in enumerate(W) if g>>j&1)
                for d in (-1,1) for s in range(k)}
    O = [orbit(g) for g in examples]
    pending = set.union(*O)
    print("k",k,"known masks' dihedral orbit sizes",list(map(len,O)),
          "overlap",len(O[0]&O[1]),"union",len(pending),flush=True)
    neq = {(a,b):mask(j for j,w in enumerate(W) if w[a]!=w[b])
           for a,b in I.combinations(range(k),2)}
    allow = [[mask(j for j,w in enumerate(W) if all(w[i]!=c for i in range(k) if s>>i&1))
              for c in range(4)] for s in range(1<<k)]
    @lru_cache(None)
    def inside(U,H):
        S = 0
        for cs in I.product(range(4),repeat=len(U)):
            if any(cs[a]==cs[b] for a,b in H):
                continue
            m = full
            for u,c in zip(U,cs):
                m &= allow[u][c]
            S |= m
        return S
    def relation(F,n):
        U = [0]*n
        H = set()
        r = full
        for f in F:
            for x,y in I.combinations(sorted(f),2):
                if y<k:
                    r &= neq[x,y]
                elif x<k:
                    U[y-k] |= 1<<x
                else:
                    H.add((x-k,y-k))
        return r & inside(tuple(U),tuple(sorted(H)))
    for n in range(4):
        T = disks(k,n)
        relations = {}
        for F in T:
            R = relation(F,n)
            assert R
            relations.setdefault(R,F)
        if n==0:
            assert len(T)=={6:14,7:42}[k]
        if n==1:
            assert len(T)=={6:84,7:330}[k]
        before = len(pending)
        separated = {g:next(((R,F) for R,F in relations.items() if not R&g),None)
                     for g in pending}
        hits = [(g,R) for g in pending for R in relations if R&g==R]
        print("interior",n,"disks",len(T),"exact relations",len(relations),
              "relation sizes",dict(sorted(Counter(R.bit_count() for R in relations).items())),
              "contained hits",len(hits),flush=True)
        for g in examples:
            if separated.get(g):
                R,F = separated[g]
                print("disjoint cap for",hex(g),"faces",F,"exact row mask",hex(R),
                      "intersection",hex(g&R),flush=True)
        for g,R in hits[:1]:
            print("CONTAINED",hex(g),"faces",relations[R],"row mask",hex(R),flush=True)
        pending = {g for g,v in separated.items() if v is None}
        print("newly separated",before-len(pending),"unseparated",len(pending),
              "seconds",round(time.monotonic()-start,1),flush=True)
        if not pending or hits:
            break
    inside.cache_clear()
```

