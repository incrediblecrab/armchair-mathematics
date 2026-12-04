```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def attach(H,m):
    return tuple(s | (((m>>v)&1)<<len(H)) for v,s in enumerate(H))+(m,)

def code(H,S):
    return sum(((H[b]>>a)&1)<<(j*(j-1)//2+i)
               for j,b in enumerate(S) for i,a in enumerate(S[:j]))

bad1,bad2 = defaultdict(set),defaultdict(set)
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    H = [0]*6
    for a,b in zip(p,p[1:]):
        H[a] |= 1<<b
        H[b] |= 1<<a
    bad1[code(H,tuple(range(5)))].add(H[5]&31)
    if H[4]&32:
        bad2[code(H,tuple(range(4)))].add((H[4]&15,H[5]&15))

@lru_cache(None)
def lift(S):
    return tuple(sum(1<<v for j,v in enumerate(S) if (m>>j)&1)
                 for m in range(1<<len(S)))

cyc = tuple((1<<((v-1)%6))|(1<<((v+1)%6)) for v in range(6))
dih = [tuple((k+d*v)%6 for v in range(6)) for k,d in product(range(6),(-1,1))]
img = [tuple(sum(1<<g[v] for v in bits(m)) for m in range(64)) for g in dih]
orbit = [min(f[m] for f in img) for m in range(64)]

def canon(K):
    poss = []
    for p in permutations(range(len(K))):
        for g,f in zip(dih,img):
            z = tuple(f[K[a]&63]+sum(((K[max(a,b)]>>(6+min(a,b)))&1)<<(6+j)
                                    for j,b in enumerate(p[:i])) for i,a in enumerate(p))
            poss.append((z,g+tuple(6+p.index(a) for a in range(len(p)))))
    return min(poss)

class Core:
    def __init__(self,K):
        H = cyc
        for m in K:
            H = attach(H,m)
        self.K,self.H = K,H
        h = self.h = len(H)
        V = [m for m in range(1<<h) if m&63]
        for S in combinations(range(h),5):
            L = lift(S)
            bad = {L[m] for m in bad1[code(H,S)]}
            if bad:
                V = [m for m in V if (m&L[-1]) not in bad]
        self.V = V
        self.id = {m:i for i,m in enumerate(V,h)}
        n = h+len(V)
        full = (1<<n)-1
        ext = full^((1<<h)-1)
        R = [s|(1<<i) for i,s in enumerate(H)] + [ext|m for m in V]
        for r,m in enumerate(V,h):
            for v in bits(m):
                R[v] |= 1<<r
        for S in combinations(range(h),4):
            bad = bad2[code(H,S)]
            if not bad:
                continue
            L = lift(S)
            G = defaultdict(int)
            for i,m in enumerate(V,h):
                G[m&L[-1]] |= 1<<i
            for a,b in bad:
                for x in bits(G[L[a]]):
                    R[x] &= ~G[L[b]]
        for r in range(h,n):
            R[r] |= 1<<r
        self.R = R
        self.C = list(combinations_with_replacement(range(h),3))
        self.ix = {c:j for j,c in enumerate(self.C)}
        nb = [list(bits(s|(1<<v))) for v,s in enumerate(H)]
        self.D = [tuple({self.ix[tuple(sorted(d))] for d in product(*(nb[v] for v in c))})
                  for c in self.C]
        self.safe = [full&~(R[a]|R[b]|R[c]) for a,b,c in self.C]

    def step(self):
        pred = {}
        for w in set(self.W):
            s = 0
            for r in bits(w):
                s |= self.R[r]
            pred[w] = s
        Q = [pred[w] for w in self.W]
        U = self.W[:]
        for i,ds in enumerate(self.D):
            u = U[i]
            for d in ds:
                u &= Q[d]
                if not u:
                    break
            U[i] = u
        changed = U!=self.W
        self.W = U
        return changed

class Link:
    def __init__(self,A,B,m,g):
        self.A,self.B = A,B
        for a,b in combinations(range(A.h+1),2):
            assert ((attach(A.H,m)[a]>>b)&1)==((B.H[g[a]]>>g[b])&1)
        self.am,self.br = 1<<A.id[m],1<<g[-1]
        self.dst = [B.ix[tuple(sorted(g[v] for v in c))] for c in A.C]
        inv = {g[v]:v for v in range(A.h)}
        self.pre = [0]*len(A.R)
        for r in range(len(B.R)):
            if r in inv:
                t = inv[r]
            else:
                nb = B.H[r] if r<B.h else B.V[r-B.h]
                t = A.id[sum(((nb>>g[v])&1)<<v for v in range(A.h))]
            self.pre[t] |= 1<<r

    def apply(self,dirty):
        A,B = self.A,self.B
        for i,j in enumerate(self.dst):
            w = A.W[i]
            if w&self.am and not B.W[j]&self.br:
                w ^= self.am
                A.W[i] = w
                dirty.add(A)
            if w!=self.last[i]:
                self.last[i] = w
                u = B.W[j] & sum(self.pre[t] for t in bits(w))
                if u!=B.W[j]:
                    B.W[j] = u
                    dirty.add(B)

start = monotonic()
cores = {():Core(())}
links = []
for depth in range(2):
    for K,A in sorted(cores.copy().items()):
        if len(K)!=depth:
            continue
        for m in A.V:
            key,g = canon(K+(m,))
            if key not in cores:
                cores[key] = Core(key)
            links.append(Link(A,cores[key],m,g))
base = cores[()]
def test(keys, timed=False):
    L = [l for l in links if l.A.K in keys and l.B.K in keys]
    As = [cores[k] for k in sorted(keys)]
    for A in As:
        A.W = A.safe[:]
    for l in L:
        l.last = [None]*len(l.dst)
    dirty = set(As)
    history = []
    while dirty:
        if timed:
            for A in As:
                A.step()
            while True:
                updates = set()
                for l in L:
                    l.apply(updates)
                if not updates:
                    break
            history.append(sum(w.bit_count() for w in base.W))
            if not all(base.W):
                return history,[c for c,w in zip(base.C,base.W) if not w],len(L)
            assert len(history)<60
        else:
            for A in dirty:
                while A.step():
                    pass
            dirty = set()
            for l in L:
                l.apply(dirty)
            if not all(base.W):
                return True
    return False

# First minimize the set of allowable anchor-mask orbits. This never
# restricts the graph or the robber; it only removes options from the cops.
active = set(cores)
for a in (63,31,27,23,15,7,9,11,5,21):
    sub = {K for K in active if all(orbit[m&63]!=a for m in K)}
    if test(sub):
        active = sub
print("surviving anchor orbits",sorted(K[0] for K in active if len(K)==1),
      "core counts",dict(Counter(map(len,active))),flush=True)

# Minimize core templates by first deleting chunks and then individual keys.
for width in (32,16,8,4,2,1):
    pairs = sorted(K for K in active if len(K)==2)
    for i in range(0,len(pairs),width):
        sub = active.difference(pairs[i:i+width])
        if test(sub):
            active = sub
    print("deletion chunk",width,"remaining pair templates",
          sum(len(K)==2 for K in active),"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>205:
        break
for K in sorted(active.copy()):
    if len(K)==1 and test(active-{K}):
        active.remove(K)

print("sufficient template library (successive adjacency masks, vertices appended after C6):",
      sorted(active),flush=True)
print("bounded-horizon cross-check: remaining cycle-state count after each cop/robber round,",
      "first winning placements, retained links:",test(active,True),flush=True)
```
