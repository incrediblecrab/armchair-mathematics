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
    return [s | (((m>>v)&1)<<len(H)) for v,s in enumerate(H)] + [m]

def edgecode(H,S):
    return sum(((H[a]>>b)&1)<<j for j,(a,b) in enumerate(combinations(S,2)))

one,two = defaultdict(set),defaultdict(set)
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    H = [0]*6
    for a,b in zip(p,p[1:]):
        H[a] |= 1<<b
        H[b] |= 1<<a
    one[edgecode(H,range(5))].add(H[5]&31)
    if H[4]&32:
        two[edgecode(H,range(4))].add((H[4]&15,H[5]&15))

@lru_cache(None)
def lift(S):
    return tuple(sum(1<<v for j,v in enumerate(S) if (m>>j)&1)
                 for m in range(1<<len(S)))

cyc = [(1<<((v-1)%6)) | (1<<((v+1)%6)) for v in range(6)]
group = [tuple((k+d*v)%6 for v in range(6)) for k,d in product(range(6),(-1,1))]
img = [{m:sum(1<<g[v] for v in bits(m)) for m in range(64)} for g in group]
@lru_cache(None)
def canonical(K):
    # Return the canonical append-mask tuple AND old-to-new vertex map.
    l = len(K)
    best = None
    for p in permutations(range(l)):  # old outside vertices in new order
        extra = tuple(sum(((K[max(a,b)]>>(6+min(a,b)))&1)<<(6+j)
                          for j,b in enumerate(p[:i])) for i,a in enumerate(p))
        for g,im in zip(group,img):
            ks = tuple(im[K[a]&63]|x for a,x in zip(p,extra))
            if best is None or ks<best:
                best = ks
                vs = g+tuple(6+p.index(a) for a in range(l))
    return best,vs

class Arena:
    def __init__(self,K):
        H = cyc[:]
        for m in K:
            H = attach(H,m)
        self.H,self.h,self.K = H,len(H),K
        h = len(H)
        types = {m for m in range(1<<h) if m&63}
        for S in combinations(range(h),5):
            V = lift(S)
            bad = {V[z] for z in one.get(edgecode(H,S),())}
            if bad:
                types = {m for m in types if (m&V[-1]) not in bad}
        self.M = sorted(types)
        self.t = {m:i for i,m in enumerate(self.M,h)}
        n = h+len(types)
        full = (1<<n)-1
        ext = full ^ ((1<<h)-1)
        R = [s|(1<<i) for i,s in enumerate(H)] + [0]*len(types)
        for i,m in enumerate(self.M,h):
            R[i] = m|ext
            for v in bits(m):
                R[v] |= 1<<i
        for S in combinations(range(h),4):
            bad = two.get(edgecode(H,S),())
            if not bad:
                continue
            V = lift(S)
            part = defaultdict(int)
            for i,m in enumerate(self.M,h):
                part[m&V[-1]] |= 1<<i
            for a,b in bad:
                y = part[V[b]]
                if y:
                    for x in bits(part[V[a]]):
                        R[x] &= ~y
        for r in range(h,n):
            R[r] |= 1<<r
        self.R = R
        self.C = list(combinations_with_replacement(range(h),3))
        self.ix = {c:j for j,c in enumerate(self.C)}
        nb = [list(bits(s|(1<<i))) for i,s in enumerate(H)]
        self.D = [tuple({self.ix[tuple(sorted(d))] for d in product(*(nb[v] for v in c))})
                  for c in self.C]
        self.W = [full&~(R[a]|R[b]|R[c]) for a,b,c in self.C]

    def settle(self):
        while True:
            cache = {w:sum(1<<r for r,s in enumerate(self.R) if s&w) for w in set(self.W)}
            replies = [cache[w] for w in self.W]
            U = self.W[:]
            for i,ds in enumerate(self.D):
                u = U[i]
                for d in ds:
                    u &= replies[d]
                U[i] = u
            if U==self.W:
                return
            self.W = U

class Link:
    def __init__(self,A,B,m,g):
        self.A,self.B = A,B
        # A is the embedded smaller core, the new vertex is the named robber.
        self.am,self.br = 1<<A.t[m],1<<g[-1]
        vs = g[:-1]
        self.dst = [B.ix[tuple(sorted(vs[v] for v in c))] for c in A.C]
        pre = [0]*len(A.R)
        for r in range(len(B.R)):
            if r in vs:
                t = vs.index(r)
            else:
                nb = B.H[r] if r<B.h else B.M[r-B.h]
                t = A.t[sum(((nb>>v)&1)<<j for j,v in enumerate(vs))]
            pre[t] |= 1<<r
        self.pre = pre
        self.old = [None]*len(A.C)

    def transfer(self):
        A,B = self.A,self.B
        change = False
        for i,j in enumerate(self.dst):
            w = A.W[i]
            if w==self.old[i]:
                continue
            self.old[i] = w
            u = B.W[j] & sum(self.pre[t] for t in bits(w))
            if u!=B.W[j]:
                B.W[j] = u
                change = True
        return change

    def name(self):
        A,B = self.A,self.B
        change = False
        for i,j in enumerate(self.dst):
            if A.W[i]&self.am and not B.W[j]&self.br:
                A.W[i] ^= self.am
                change = True
        return change

    def mandatory(self):
        # If B is known to occur for THIS embedding, every survivor needs
        # some lift, not necessarily the newly named vertex.
        A,B = self.A,self.B
        change = False
        for i,j in enumerate(self.dst):
            w = A.W[i]
            u = sum(1<<t for t in bits(w) if self.pre[t]&B.W[j])
            if u!=w:
                A.W[i] = u
                change = True
        return change

start = monotonic()
arenas = {():Arena(())}
base = arenas[()]
forced = canonical((42,21|64))[0]
for depth in range(3):
    for K,A in list(arenas.items()):
        if len(K)!=depth or (depth==2 and K!=forced):
            continue
        for m in A.M:
            key,g = canonical(K+(m,))
            if key not in arenas:
                arenas[key] = Arena(key)
print("core orbits:",dict(Counter(map(len,arenas))),"build seconds",round(monotonic()-start,1),flush=True)

# Every one-vertex extension in the library participates, even if reached by
# naming from a different parent. Thus one may forget either unused anchor.
links = []
mand = []
for K,A in arenas.items():
    if len(K)==3:
        continue
    for m in A.M:
        key,g = canonical(K+(m,))
        if key not in arenas:
            continue
        L = Link(A,arenas[key],m,g)
        links.append(L)
        # Once the alternating-start lemma is verified, each counterexample
        # contains a 42--21 edge. For a star with a specified alternating
        # vertex we CANNOT demand such an edge at every vertex of that type.
        # Only the unanchored cycle can unconditionally require either type.
        if not K and m in (21,42):
            mand.append(L)
print("extension links",len(links),"elapsed",round(monotonic()-start,1),flush=True)

alt = ((0,2,4),(1,3,5))
def altmasks():
    return [[base.M[r-6] if r>=6 else -1-r for r in bits(base.W[base.ix[c]])] for c in alt]

dirty = set(arenas.values())
for it in range(50):
    for A in dirty:
        A.settle()
    dirty = set()
    for L in links:
        if L.name():
            dirty.add(L.A)
    al = altmasks()
    if all(set(x)<=set([m]) for x,m in zip(al,(42,21))):
        for L in mand:
            if L.mandatory():
                dirty.add(L.A)
    for L in links:
        if L.transfer():
            dirty.add(L.B)
    P = arenas[forced]
    key,g = canonical((42,21|64))
    named = [bool(P.W[P.ix[tuple(sorted(g[v] for v in c))]] & (1<<g[r]))
             for c,r in zip(alt,(6,7))]
    print("round",it+1,"cycle states",sum(w.bit_count() for w in base.W),
          "alternate",altmasks(),"forced pair states",sum(w.bit_count() for w in P.W),
          "named",named,"dirty",len(dirty),"elapsed",round(monotonic()-start,1),flush=True)
    if not all(base.W) or (al==[[42],[21]] and (not all(P.W) or not all(named))):
        print("Universal obstruction: winning cycle placements",[c for c,w in zip(base.C,base.W) if not w],
              "winning forced-core placements",[c for c,w in zip(P.C,P.W) if not w],flush=True)
        break
    if not dirty or monotonic()-start>235:
        break
```
