```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from functools import reduce
from operator import or_

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def mask(xs):
    return sum(1 << x for x in xs)

def union(xs):
    return reduce(or_, xs, 0)

def attach(H, m):
    return [s | (((m >> v) & 1) << len(H)) for v,s in enumerate(H)] + [m]

cycle = [mask(((v-1)%6, (v+1)%6)) for v in range(6)]
templates = [(), (5,), (11,), (21,), (5,85), (7,89), (11,42), (11,54)]

# Keep all cycle labels, with only the order of the two anchor vertices
# normalized. Generate the cores before constructing any game transitions.
keys = {()}
for k,d in product(range(6), (-1,1)):
    def rotate(m):
        return mask((k+d*v)%6 for v in bits(m))
    for T in templates[1:]:
        a = rotate(T[0])
        if len(T) == 1:
            keys.add((a,))
        else:
            lo,hi = sorted((a, rotate(T[1]&63)))
            keys.add((lo, hi + (T[1]&64)))

# Compute forbidden extensions from the adjacency matrices of the 360
# distinct labeled paths. Last two positions are the two exterior vertices.
def code(H, S):
    return tuple((H[a] >> b) & 1 for a,b in combinations(S,2))

bad = {4:{}, 5:{}}
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    H = [0]*6
    for a,b in zip(p,p[1:]):
        H[a] |= 1<<b
        H[b] |= 1<<a
    bad[5].setdefault(code(H,range(5)),set()).add(H[5]&31)
    if H[4]&32:
        bad[4].setdefault(code(H,range(4)),set()).add((H[4]&15,H[5]&15))

class Core:
    def __init__(self, K):
        H = cycle[:]
        for m in K:
            H = attach(H,m)
        self.H = H
        h = self.h = len(H)
        V = [m for m in range(1<<h) if m&63]
        for S in combinations(range(h),5):
            f = bad[5].get(code(H,S),())
            vs = mask(S)
            banned = {mask(S[i] for i in bits(m)) for m in f}
            V = [m for m in V if m&vs not in banned]
        self.V = V
        self.idx = {m:i for i,m in enumerate(V,h)}
        n = h+len(V)
        full = (1<<n)-1
        ext = full ^ ((1<<h)-1)
        R = [s|(1<<i) for i,s in enumerate(H)] + [ext|m for m in V]
        for r,m in enumerate(V,h):
            for v in bits(m):
                R[v] |= 1<<r
        for S in combinations(range(h),4):
            f = bad[4].get(code(H,S),())
            if not f:
                continue
            vs = mask(S)
            groups = {}
            for r,m in enumerate(V,h):
                t = m&vs
                groups[t] = groups.get(t,0)|(1<<r)
            G = [groups.get(mask(S[j] for j in bits(z)),0) for z in range(16)]
            for a,b in f:
                for r in bits(G[a]):
                    R[r] &= ~G[b]
        for r in range(n):
            R[r] |= 1<<r
        assert all(R[j]&(1<<i) for i,s in enumerate(R) for j in bits(s))
        self.R = R
        self.C = list(combinations_with_replacement(range(h),3))
        self.ci = {c:j for j,c in enumerate(self.C)}
        nb = [list(bits(R[v]&((1<<h)-1))) for v in range(h)]
        self.D = [tuple({self.ci[tuple(sorted(ds))] for ds in product(*(nb[v] for v in c))})
                  for c in self.C]
        self.W = [full&~(R[a]|R[b]|R[c]) for a,b,c in self.C]

    def round(self):
        P = {w:union(self.R[r] for r in bits(w)) for w in set(self.W)}
        replies = [P[w] for w in self.W]
        for i,ds in enumerate(self.D):
            w = self.W[i]
            for d in ds:
                w &= replies[d]
                if not w:
                    break
            self.W[i] = w

cores = {k:Core(k) for k in sorted(keys)}
root = cores[()]
links = []
for k,B in cores.items():
    for x in range(6,B.h):
        old = [i for i in range(B.h) if i!=x]
        parent = tuple(B.H[i]&63 for i in old if i>=6)
        if parent not in cores:
            continue
        A = cores[parent]
        def restrict(s):
            return mask(j for j,v in enumerate(old) if s&(1<<v))
        assert [restrict(B.H[i]) for i in old] == A.H
        named = 1<<A.idx[restrict(B.H[x])]
        dest = [B.ci[tuple(old[v] for v in c)] for c in A.C]
        pre = [0]*len(A.R)
        for r in range(len(B.R)):
            if r in old:
                t = old.index(r)
            else:
                nb = B.H[r] if r<B.h else B.V[r-B.h]
                t = A.idx[restrict(nb)]
            pre[t] |= 1<<r
        links.append((A,B,1<<x,named,dest,pre))

def knowledge_closure():
    while True:
        changed = False
        for A,B,x,named,dest,pre in links:
            for i,j in enumerate(dest):
                w = A.W[i]
                if w&named and not B.W[j]&x:
                    w ^= named
                    A.W[i] = w
                    changed = True
                u = B.W[j] & union(pre[t] for t in bits(w))
                if u != B.W[j]:
                    B.W[j] = u
                    changed = True
        if not changed:
            return

print("Labeled cores by number of anchors:", dict(Counter(map(len,keys))),
      "literal anchor-deletion links:",len(links))
alt = root.ci[(0,2,4)]
first_empty = {}
for t in range(41):
    knowledge_closure()
    for i,c in enumerate(root.C):
        if not root.W[i]:
            first_empty.setdefault(c,t)
    print("horizon",t,"cycle states",sum(w.bit_count() for w in root.W),
          "empty cycle placements",len(first_empty),
          "surviving 024 masks",[root.V[r-6] for r in bits(root.W[alt])],flush=True)
    if not any(root.W):
        break
    for A in cores.values():
        A.round()
print("first empty horizons by multiplicity:",dict(sorted(Counter(first_empty.values()).items())))
print("first empty horizon for three cops together:",first_empty.get((0,0,0)))
```
