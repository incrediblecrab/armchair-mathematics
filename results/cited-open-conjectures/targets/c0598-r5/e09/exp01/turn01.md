```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="biclique4-", dir="."))
source = r'''
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from functools import reduce
from operator import and_
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def code(g, S):
    return sum(((g[v] >> w) & 1) << j
               for j,(v,w) in enumerate(combinations(S,2)))

P6 = set()
bad5 = defaultdict(set)
bad4 = defaultdict(set)
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    g = [0]*6
    for v,w in zip(p,p[1:]):
        g[v] |= 1<<w
        g[w] |= 1<<v
    P6.add(code(g,range(6)))
    bad5[code(g,range(5))].add(g[5]&31)
    if g[4] & 32:
        bad4[code(g,range(4))].add((g[4]&15,g[5]&15))
assert len(P6) == 360

def extend(g,m):
    n = len(g)
    return tuple(a | (((m>>i)&1)<<n) for i,a in enumerate(g)) + (m,)

def seeds():
    for s in (1,2):
        shores = (tuple(range(s)),tuple(range(s,4)))
        within = [e for S in shores for e in combinations(S,2)]
        cross = list(product(*shores))
        re = list(combinations(range(1,4),2))
        perms = [p for p in permutations(range(4)) if p[0]==0
                 and set(p[:s])==set(range(s))]
        seen = set()
        for h,t in product(range(1<<len(within)),range(8)):
            if (h,t) in seen:
                continue
            H = [within[j] for j in bits(h)]
            T = [re[j] for j in bits(t)]
            orbit = set()
            for p in perms:
                def image(E,order):
                    return sum(1<<order.index(tuple(sorted((p[i],p[j])))) for i,j in E)
                orbit.add((image(H,within),image(T,re)))
            seen.update(orbit)
            g = [0]*8
            for i,j in cross+H+[(i,4+i) for i in range(4)]+[(4,4+j) for j in (1,2,3)]+[(4+i,4+j) for i,j in T]:
                g[i] |= 1<<j
                g[j] |= 1<<i
            yield (s,h,t),len(orbit),tuple(g)

def templates(g):
    n = len(g)
    a = np.arange(1<<n,dtype=np.int64)
    ok = (a&15)!=0
    for S in combinations(range(n),5):
        d = bad5.get(code(g,S))
        if not d:
            continue
        U = sum(1<<v for v in S)
        z = a & U
        for b in d:
            ok &= z != sum(1<<S[j] for j in bits(b))
    return list(map(int,a[ok]))

class Model:
    def __init__(self,g):
        self.g = g
        n = self.n = len(g)
        masks = self.masks = templates(g)
        N = n+len(masks)
        full = self.full = (1<<N)-1
        outside = full ^ ((1<<n)-1)
        contact = [sum(1<<(n+j) for j,m in enumerate(masks) if m>>v&1) for v in range(n)]
        nb = [a|(1<<i)|contact[i] for i,a in enumerate(g)]
        nb += [m|outside for m in masks]
        for S in combinations(range(n),4):
            d = bad4.get(code(g,S))
            if not d:
                continue
            groups = [outside]
            for v in S:
                groups = [b & ~contact[v] for b in groups]+[b & contact[v] for b in groups]
            cut = [0]*16
            for a,b in d:
                cut[a] |= groups[b]
            for a,B in enumerate(cut):
                if B:
                    for j in bits(groups[a]):
                        nb[j] &= ~B
        for j in range(n,N):
            nb[j] |= 1<<j
        self.nb = nb
        cop = self.cop = list(combinations_with_replacement(range(n),3))
        ix = self.ix = {C:i for i,C in enumerate(cop)}
        closed = [tuple(bits(a|(1<<i))) for i,a in enumerate(g)]
        self.moves = [sorted({ix[tuple(sorted(d))] for d in product(*(closed[v] for v in C))}) for C in cop]
        self.T = [full & ~(nb[a]|nb[b]|nb[c]) for a,b,c in cop]

    def settle(self,req):
        pairs = [(self.ix[C],r) for C,r in req]
        T = self.T
        for i in range(10000):
            if any(not (T[j]>>r&1) for j,r in pairs):
                return ("required",i)
            if 0 in T:
                return ("opening",i)
            dil = {}
            for b in set(T):
                z = 0
                for v in bits(b):
                    z |= self.nb[v]
                    if z==self.full:
                        break
                dil[b] = z
            D = [dil[b] for b in T]
            new = [reduce(and_,(D[j] for j in ds),b) for b,ds in zip(T,self.moves)]
            if new==T:
                self.T=T
                return ("fixed",i)
            T=new
        raise RuntimeError("no stabilization")

    def obligation(self,req):
        by = defaultdict(int)
        for C,r in req:
            by[self.ix[C]] |= 1<<r
        bestkey = None
        best = None
        def put(j,b,src):
            nonlocal bestkey,best
            if b & by[j]:
                return
            key = (b.bit_count(), (b & ((1<<self.n)-1)).bit_count(), src is None,j)
            if bestkey is None or key<bestkey:
                bestkey,best = key,(src,self.cop[j],tuple(bits(b)))
        for C,r in sorted(req):
            for j in self.moves[self.ix[C]]:
                put(j,self.nb[r]&self.T[j],(C,r))
        for j,b in enumerate(self.T):
            put(j,b,None)
        return best

def rootreq():
    return frozenset((tuple(j for j in range(4) if j!=i),4+i) for i in range(4))
'''
(work/"engine.py").write_text(source, encoding="ascii")
exec(compile(source, str(work/"engine.py"), "exec"))
print("engine", work/"engine.py", flush=True)
counts = Counter()
for label,mult,g in seeds():
    if any(code(g,S) in P6 for S in combinations(range(8),6)):
        status = ("induced P6",)
    else:
        M = Model(g)
        status = M.settle(rootreq())
        if status[0] == "fixed":
            src,D,reply = M.obligation(rootreq())
            print("survivor", label, "multiplicity", mult, "types", len(M.masks),
                  "obligation", src,D,
                  "old", [v for v in reply if v<8],
                  "new masks", [M.masks[v-8] for v in reply if v>=8], flush=True)
    counts[label[0],status,"orbits"] += 1
    counts[label[0],status,"labeled"] += mult
print("counts (shore size, status, unit)", sorted(counts.items()))
```
