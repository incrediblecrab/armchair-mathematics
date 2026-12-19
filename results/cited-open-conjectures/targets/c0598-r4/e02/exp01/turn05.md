```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import defaultdict

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def attach(H,m):
    return [s | (((m>>v)&1)<<len(H)) for v,s in enumerate(H)] + [m]

def edgecode(H,S):
    return sum(((H[a]>>b)&1)<<i for i,(a,b) in enumerate(combinations(S,2)))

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

def patterns(S):
    return [sum(1<<v for j,v in enumerate(S) if (m>>j)&1)
            for m in range(1<<len(S))]

class Arena:
    def __init__(self,H):
        self.H = H
        h = self.h = len(H)
        M = {m for m in range(1<<h) if m&63}
        for S in combinations(range(h),5):
            V = patterns(S)
            bad = {V[z] for z in one.get(edgecode(H,S),())}
            if bad:
                M = {m for m in M if (m&V[-1]) not in bad}
        self.M = sorted(M)
        self.t = {m:h+i for i,m in enumerate(self.M)}
        n = h+len(M)
        full = (1<<n)-1
        ext = full ^ ((1<<h)-1)
        R = [s|(1<<i) for i,s in enumerate(H)] + [0]*len(M)
        for i,m in enumerate(self.M,h):
            R[i] = m | ext
            for v in bits(m):
                R[v] |= 1<<i
        for S in combinations(range(h),4):
            forbidden = two.get(edgecode(H,S),())
            if not forbidden:
                continue
            V = patterns(S)
            group = defaultdict(int)
            for i,m in enumerate(self.M,h):
                group[m&V[-1]] |= 1<<i
            for a,b in forbidden:
                ys = group[V[b]]
                if ys:
                    for x in bits(group[V[a]]):
                        R[x] &= ~ys
        for i in range(h,n):
            R[i] |= 1<<i
        self.R = R
        self.C = list(combinations_with_replacement(range(h),3))
        self.ix = {c:i for i,c in enumerate(self.C)}
        nb = [list(bits(s|(1<<v))) for v,s in enumerate(H)]
        self.D = [sorted({self.ix[tuple(sorted(d))] for d in product(*(nb[v] for v in c))})
                  for c in self.C]
        self.W = [full & ~(R[a]|R[b]|R[c]) for a,b,c in self.C]

    def settle(self):
        while True:
            cache = {}
            for w in set(self.W):
                cache[w] = sum(1<<r for r,s in enumerate(self.R) if s&w)
            reply = [cache[w] for w in self.W]
            U = self.W[:]
            for i,ds in enumerate(self.D):
                for d in ds:
                    U[i] &= reply[d]
            if U==self.W:
                return
            self.W = U

class Link:
    # small.H is embedded as the indicated vertices of big.H.
    def __init__(self,small,big,verts):
        self.small,self.big = small,big
        self.placements = [big.ix[tuple(sorted(verts[v] for v in c))] for c in small.C]
        self.proj = []
        self.pre = [0]*len(small.R)
        for r in range(len(big.R)):
            if r in verts:
                s = verts.index(r)
            else:
                nb = big.H[r] if r<big.h else big.M[r-big.h]
                m = sum(((nb>>v)&1)<<j for j,v in enumerate(verts))
                s = small.t[m]
            self.proj.append(s)
            self.pre[s] |= 1<<r

    def restrict_big(self):
        for j,i in enumerate(self.placements):
            self.big.W[i] &= sum(self.pre[s] for s in bits(self.small.W[j]))

    def restrict_small_if_big_core_exists(self):
        for j,i in enumerate(self.placements):
            w = self.small.W[j]
            self.small.W[j] = sum(1<<s for s in bits(w) if self.pre[s]&self.big.W[i])

cyc = [(1<<((v-1)%6)) | (1<<((v+1)%6)) for v in range(6)]
base = Arena(cyc)
stars = {m:Arena(attach(cyc,m)) for m in base.M}
links = {m:Link(base,S,list(range(6))) for m,S in stars.items()}
alt = [(0,2,4),(1,3,5)]
def signature():
    return sum(w.bit_count() for w in base.W)
def display(label):
    print(label, "cycle states",signature(),"nonempty placements",sum(map(bool,base.W)),
          "alternating start masks",
          [[base.M[r-6] if r>=6 else -1-r for r in bits(base.W[base.ix[c]])] for c in alt],
          flush=True)

def learn_from_stars():
    for m,S in stars.items():
        L = links[m]
        L.restrict_big()
        S.settle()
        for j,i in enumerate(L.placements):
            # If r has mask m, cops may name that actual r as core vertex 6.
            if not S.W[i] & (1<<6):
                base.W[j] &= ~(1<<base.t[m])
    base.settle()

base.settle()
for it in range(100):
    old = base.W[:]
    learn_from_stars()
    display(("dynamic single anchor",it+1))
    if old==base.W:
        break

i0,i1 = [base.ix[c] for c in alt]
if not all(base.W):
    print("A winning cycle placement already exists:", [c for c,w in zip(base.C,base.W) if not w])
else:
    # From 024 all cops can move to 135 and conversely. Therefore a surviving
    # actual initial r of mask 42 must have an adjacent vertex of mask 21.
    assert base.W[i0] == 1<<base.t[42] and base.W[i1] == 1<<base.t[21]
    assert i1 in base.D[i0] and i0 in base.D[i1]
    pair = Arena(attach(attach(cyc,42),21 | 64))
    L0 = Link(base,pair,list(range(6)))
    Ls = [Link(stars[m],pair,list(range(6))+[v]) for m,v in [(42,6),(21,7)]]
    print("forced adjacent alternating witnesses: enlarged core masks",len(pair.M))
    for it in range(100):
        old = base.W[:]
        for L in Ls:
            L.restrict_big()
        L0.restrict_big()
        pair.settle()
        # Every candidate graph contains this core, even if the current
        # robber is neither endpoint of the forced edge.
        L0.restrict_small_if_big_core_exists()
        # At an alternating start we may specifically choose the actual
        # robber as the corresponding endpoint of this edge.
        named = [bool(pair.W[pair.ix[c]]&(1<<v)) for c,v in zip(alt,(6,7))]
        for i,ok in zip((i0,i1),named):
            if not ok:
                base.W[i] = 0
        base.settle()
        learn_from_stars()
        display(("forced pair feedback",it+1))
        print("pair-arena surviving states",sum(w.bit_count() for w in pair.W),
              "named alternating robber survives",named,flush=True)
        if old==base.W:
            break
    print("winning cycle placements:",[c for c,w in zip(base.C,base.W) if not w])
    if all(base.W):
        for c in ((0,1,2),(0,1,3),(0,2,4),(0,6,7),(1,6,7)):
            print("pair core",c,"safe core vertices / exterior masks left:",
                  [r for r in bits(pair.W[pair.ix[c]]) if r<8],
                  [pair.M[r-8] for r in bits(pair.W[pair.ix[c]]) if r>=8])
```
