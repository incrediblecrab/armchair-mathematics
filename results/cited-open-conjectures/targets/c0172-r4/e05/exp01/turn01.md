```python
from pathlib import Path
from tempfile import mkdtemp
import shutil

work = Path(mkdtemp(prefix="quadfan_", dir=".")).resolve()
print("Workspace:", work, "C++ compiler:", shutil.which("g++"), flush=True)
src = r'''
from functools import lru_cache
from itertools import permutations, product
from time import monotonic
from collections import Counter

PERMS = list(permutations(range(4)))
MT = {p: tuple(sum(1 << p[i] for i in range(4) if m >> i & 1)
               for m in range(16)) for p in PERMS}

@lru_cache(None)
def rename(c):
    k = tuple(dict.fromkeys(c))
    a = tuple(k.index(x) for x in c)
    return a, tuple(MT[p] for p in PERMS if tuple(p[x] for x in c) == a)

def orders(n):
    return [tuple((i + t*j) % n for j in range(n))
            for t in (1, -1) for i in range(n)]

def bits(p):
    while p:
        x = p & -p
        yield x.bit_length() - 1
        p ^= x

class Engine:
    def __init__(self, cap=True):
        self.cap = tuple(15 if cap and i.bit_count() >= 3 else i for i in range(16))
        self.S = {3: [], 4: []}
        self.ids = {3: {}, 4: {}}

    def state(self, c, m):
        a, maps = rename(c)
        m = tuple(self.cap[x] for x in m)
        key = a, min(tuple(T[x] for x in m) for T in maps)
        n = len(c)
        j = self.ids[n].get(key)
        if j is None:
            j = len(self.S[n])
            self.ids[n][key] = j
            self.S[n].append(key)
        return j

    def seed(self, mark):
        P = 0
        for c in product(range(4), repeat=3):
            if mark and len(set(c)) != 3: continue
            h = 1 << (6-sum(c)) if mark else 0
            m = tuple(h | (1 << c[i-1]) | (1 << c[(i+1)%3]) for i in range(3))
            P |= 1 << self.state(c, m)
        return (3 if mark else 2,)*3, P

    @lru_cache(None)
    def sym(self, n, j, o):
        c, m = self.S[n][j]
        return 1 << self.state(tuple(c[i] for i in o), tuple(m[i] for i in o))

    @lru_cache(None)
    def stepstate(self, n, j, l, f):
        c, m = self.S[n][j]
        q = 0
        for z in range(4):
            Z = 1 << z
            u = list(m)
            h = 0
            for i in range(l+1):
                u[i] |= Z
                h |= 1 << c[i]
            for i in range(l):
                if not (f >> i & 1): continue
                a,b = c[i:i+2]
                if a == b or a == z or b == z: break
                H = 1 << (6-a-b-z)
                u[i] |= H
                u[i+1] |= H
                h |= H
            else:
                if all(u[i].bit_count() >= 3 for i in range(1,l)):
                    C = (c[0],z)+c[l:]
                    M = (u[0],h)+tuple(u[l:])
                    q |= 1 << self.state(C,M)
        return q

    @lru_cache(maxsize=200000)
    def chunk(self, n, block, byte, op):
        q = 0
        for j in bits(byte):
            if op[0] == 's':
                q |= self.sym(n, 8*block+j, op[1])
            else:
                q |= self.stepstate(n, 8*block+j, op[1], op[2])
        return q

    def image(self,n,p,op):
        q = 0
        for i,b in enumerate(p.to_bytes((p.bit_length()+7)//8,'little')):
            if b: q |= self.chunk(n,i,b,op)
        return q

    def orient(self,D,P,o):
        return tuple(D[i] for i in o), self.image(len(D),P,('s',o))

    def canon(self,D,P):
        return min((*self.orient(D,P,o),o) for o in orders(len(D)))

    def step(self,D,P,l,f):
        return ((3,min(3,l+1+f.bit_count()),3)+D[l+1:],
                self.image(len(D),P,('t',l,f)))

    def good(self,D,P):
        return any(all(x.bit_count() >= d for x,d in zip(self.S[len(D)][j][1],D))
                   for j in bits(P))

def search(E, levels, limit, seconds):
    start = monotonic()
    parents = {}
    front = []
    for mark in range(2):
        d,p,o = E.canon(*E.seed(mark))
        parents[d,p] = (mark,o)
        front.append((d,p))
        assert E.good(d,p)
    transitions = 0
    print("depth 0:",len(front),"profiles",flush=True)
    for depth in range(1,levels+1):
        fresh = []
        for D,P in front:
            n = len(D)
            for i in range(n):
                A,B = E.orient(D,P,orders(n)[i])
                for l in range(1,n):
                    if n+2-l > 4: continue
                    for f in range(1<<l):
                        h,q,o = E.canon(*E.step(A,B,l,f))
                        transitions += 1
                        if (h,q) in parents: continue
                        parents[h,q] = ((D,P),i,l,f,o)
                        if not E.good(h,q):
                            trace = []
                            v = (h,q)
                            while len(parents[v]) == 5:
                                v,i0,l0,f0,o0 = parents[v]
                                trace.append((i0,l0,f0,o0))
                            print("FAILURE: seed and moves:",parents[v],trace[::-1],flush=True)
                            return
                        fresh.append((h,q))
            if len(parents)>=limit or monotonic()-start>seconds:
                print("partial depth", depth, "total tested profiles", len(parents),
                      "transitions",transitions,"state IDs",{n:len(E.S[n]) for n in (3,4)},flush=True)
                return
        print("depth",depth,"new",len(fresh),"cumulative",len(parents),
              "transitions",transitions,"new by boundary",dict(Counter(len(d) for d,p in fresh)),
              "max states",max((p.bit_count() for d,p in fresh),default=0),
              "seconds",round(monotonic()-start,2),flush=True)
        if not fresh:
            print("CLOSED",flush=True)
            return
        front = fresh
'''
(work / "fan.py").write_text(src)
import sys
sys.path.insert(0,str(work))
from fan import Engine, search
# First measure growth. Three or more seen colors are equivalent for every
# continuation, but no boundary state is assembled from separate marginals.
search(Engine(cap=True), levels=30, limit=12000, seconds=100)
```
