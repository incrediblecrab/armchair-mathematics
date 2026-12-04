```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def attach(H,m):
    return tuple(s | (((m>>v)&1)<<len(H)) for v,s in enumerate(H)) + (m,)

def union(it):
    s = 0
    for x in it:
        s |= x
    return s

# Independent P6 recognizer: exhaust all 2^15 labeled six-vertex graphs.
# Bits come in blocks of lengths 1,2,3,4,5, in order of the later endpoint.
bad1,bad2 = defaultdict(set),defaultdict(set)
pathcount = 0
for g in range(32768):
    E = [0]*6
    for v in range(1,6):
        E[v] = (g>>(v*(v-1)//2)) & ((1<<v)-1)
        for w in bits(E[v]):
            E[w] |= 1<<v
    if sorted(x.bit_count() for x in E)!=[1,1,2,2,2,2]:
        continue
    seen = 1
    for _ in range(5):
        seen |= union(E[v] for v in bits(seen))
    if seen!=63:
        continue
    pathcount += 1
    bad1[g&1023].add(g>>10)
    if g&(1<<14):
        bad2[g&63].add(((g>>6)&15,(g>>10)&15))
assert pathcount==360

@lru_cache(None)
def lifts(S):
    return tuple(sum(1<<v for j,v in enumerate(S) if (m>>j)&1)
                 for m in range(1<<len(S)))

def induced_code(H,S):
    return sum(((H[b]>>a)&1)<<(j*(j-1)//2+i)
               for j,b in enumerate(S) for i,a in enumerate(S[:j]))

cycle = tuple((1<<((v-1)%6))|(1<<((v+1)%6)) for v in range(6))
dih = [tuple((k+d*v)%6 for v in range(6)) for k,d in product(range(6),(-1,1))]
trans = [tuple(sum(1<<g[v] for v in bits(m)) for m in range(64)) for g in dih]
orbit = [min(f[m] for f in trans) for m in range(64)]

@lru_cache(None)
def canon(K):
    out = None
    h = len(K)
    for p in permutations(range(h)):
        extra = tuple(sum(((K[max(a,b)]>>(6+min(a,b)))&1)<<(6+j)
                          for j,b in enumerate(p[:i])) for i,a in enumerate(p))
        for g,f in zip(dih,trans):
            z = tuple(f[K[a]&63]+x for a,x in zip(p,extra))
            if out is None or z<out[0]:
                out = (z,g+tuple(6+p.index(a) for a in range(h)))
    return out

class Arena:
    def __init__(self,K):
        H = cycle
        for m in K:
            H = attach(H,m)
        self.H = H
        h = self.h = len(H)
        V = [m for m in range(1<<h) if m&63]
        for S in combinations(range(h),5):
            L = lifts(S)
            bad = {L[m] for m in bad1[induced_code(H,S)]}
            if bad:
                V = [m for m in V if m&L[-1] not in bad]
        self.V = V
        self.id = {m:i for i,m in enumerate(V,h)}
        n = h+len(V)
        full = (1<<n)-1
        ext = full^((1<<h)-1)
        R = [s|(1<<v) for v,s in enumerate(H)] + [ext|m for m in V]
        for i,m in enumerate(V,h):
            for v in bits(m):
                R[v] |= 1<<i
        for S in combinations(range(h),4):
            bad = bad2[induced_code(H,S)]
            if not bad:
                continue
            L = lifts(S)
            groups = defaultdict(int)
            for i,m in enumerate(V,h):
                groups[m&L[-1]] |= 1<<i
            for a,b in bad:
                ys = groups[L[b]]
                if ys:
                    for x in bits(groups[L[a]]):
                        R[x] &= ~ys
        for r in range(h,n):
            R[r] |= 1<<r
        self.R = R
        self.C = list(combinations_with_replacement(range(h),3))
        self.ix = {c:j for j,c in enumerate(self.C)}
        nb = [tuple(bits(s|(1<<v))) for v,s in enumerate(H)]
        self.D = [tuple({self.ix[tuple(sorted(d))] for d in product(*(nb[v] for v in c))})
                  for c in self.C]
        self.safe = [full&~(R[a]|R[b]|R[c]) for a,b,c in self.C]
        self.W = self.safe[:]

    def settle(self):
        while True:
            # Closed neighborhoods are symmetric, so the robber predecessor
            # set is the union of closed neighborhoods of all safe replies.
            pred = {w:union(self.R[v] for v in bits(w)) for w in set(self.W)}
            back = [pred[w] for w in self.W]
            U = self.W[:]
            for i,ds in enumerate(self.D):
                u = U[i]
                for d in ds:
                    u &= back[d]
                    if not u:
                        break
                U[i] = u
            if U==self.W:
                return
            self.W = U

class Link:
    def __init__(self,A,B,m,g):
        self.A,self.B = A,B
        assert all(((A.H[i]>>j)&1)==((B.H[g[i]]>>g[j])&1)
                   for i,j in combinations(range(A.h),2))
        assert all(((m>>i)&1)==((B.H[g[-1]]>>g[i])&1) for i in range(A.h))
        self.smalltype,self.named = 1<<A.id[m],1<<g[-1]
        self.dest = [B.ix[tuple(sorted(g[v] for v in c))] for c in A.C]
        inv = {g[v]:v for v in range(A.h)}
        self.pre = [0]*len(A.R)
        for r in range(len(B.R)):
            if r in inv:
                t = inv[r]
            else:
                s = B.H[r] if r<B.h else B.V[r-B.h]
                t = A.id[sum(((s>>g[v])&1)<<v for v in range(A.h))]
            self.pre[t] |= 1<<r
        self.last = [None]*len(A.C)

    def update(self,dirty):
        A,B = self.A,self.B
        for i,j in enumerate(self.dest):
            # Name only the actual current robber; never require a witness
            # of some specified type to exist elsewhere in a graph.
            if A.W[i]&self.smalltype and not B.W[j]&self.named:
                A.W[i] ^= self.smalltype
                dirty.add(A)
            # Forget the unoccupied named vertex, retaining the actual robber.
            w = A.W[i]
            if self.last[i]!=w:
                self.last[i] = w
                u = B.W[j] & union(self.pre[t] for t in bits(w))
                if u!=B.W[j]:
                    B.W[j] = u
                    dirty.add(B)

library = {():Arena(())}
special = canon((42,85))[0]
started = monotonic()
def experiment(allowed,maxdepth):
    active = {()}
    L = []
    for depth in range(maxdepth):
        for K in sorted(active.copy()):
            if len(K)!=depth:
                continue
            A = library[K]
            for m in A.V:
                if orbit[m&63] not in allowed:
                    continue
                key,g = canon(K+(m,))
                if depth==2 and special!=K:
                    # Include this link only if the resulting three-anchor
                    # core contains the special pair in some other order.
                    H = attach(A.H,m)
                    if not any((H[i]&63,H[j]&63) in ((21,42),(42,21)) and H[i]&(1<<j)
                               for i,j in combinations(range(6,9),2)):
                        continue
                if key not in library:
                    library[key] = Arena(key)
                active.add(key)
                L.append(Link(A,library[key],m,g))
    for k in active:
        library[k].W = library[k].safe[:]
    base = library[()]
    dirty = {library[k] for k in active}
    hist = []
    while dirty:
        for A in dirty:
            A.settle()
        dirty = set()
        for link in L:
            link.update(dirty)
        hist.append(sum(w.bit_count() for w in base.W))
        if not all(base.W):
            break
    empty = [c for c,w in zip(base.C,base.W) if not w]
    print("nameable mask orbits",sorted(allowed),"depth",maxdepth,
          "cores by depth",dict(sorted(Counter(map(len,active)).items())),
          "links",len(L),"cycle-state history",hist,
          "winning starts",len(empty),"first",empty[:1],
          "seconds",round(monotonic()-started,1),flush=True)
    return bool(empty)

allorbits = {orbit[m] for m in library[()].V}
for allowed,depth in [({5,21},2),({5,9,21},2),({5,9,11,21},2),
                      (allorbits,2),(allorbits,3)]:
    if experiment(allowed,depth):
        break
```
