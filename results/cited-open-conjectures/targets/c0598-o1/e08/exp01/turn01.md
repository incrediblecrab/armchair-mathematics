```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="p6_traces_"))
source = r'''
from itertools import combinations, combinations_with_replacement
from functools import reduce
from operator import or_
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def mask(xs):
    return sum(1 << x for x in xs)

def paths(S):
    n = len(S)
    adj = [mask(j for j,t in enumerate(S) if not s&t) for s in S]
    seg = [set() for _ in range(6)]
    seg[0].add((0,0,0))
    counts = [0]*7
    def visit(i, used, earlier, near, length):
        counts[length] += 1
        if length == 6:
            raise ValueError("seed contains an induced P6")
        cover = used | earlier | adj[i]
        seg[length].add((used,near,cover))
        for j in bits(adj[i] & ~(used|earlier)):
            visit(j, used | (1<<j), earlier | adj[i], near, length+1)
    for i in range(n):
        visit(i,1<<i,0,1<<i,1)
    return adj,seg,counts[1:]

class Game:
    def __init__(self,S):
        S = self.S = tuple(sorted(S))
        assert len(set(S)) == len(S) and all(s.bit_count()==3 for s in S)
        U = self.U = reduce(or_, S)
        labels = list(bits(U))
        n = len(S)
        adj, seg, self.pathcounts = paths(S)
        self.adj = adj
        raw = [mask(c) for k in range(4) for c in combinations(labels,k)]

        def pattern_getter(T):
            allT = (1<<len(T))-1
            near = [mask(j for j,t in enumerate(T) if not t&s) for s in S]
            cache = {}
            def pattern(sel, req):
                key = (sel,req)
                if key not in cache:
                    v = allT
                    for i in bits(sel):
                        v &= near[i] if req & (1<<i) else ~near[i]
                    cache[key] = v
                return cache[key]
            return pattern

        # Removing the new vertex of a P6 splits it into two
        # anticomplete paths. Their designated ends must see the new vertex.
        pattern = pattern_getter(raw)
        bad = 0
        for a in range(3):
            for A,x,cover in seg[a]:
                for B,y,_ in seg[5-a]:
                    if not cover&B:
                        bad |= pattern(A|B,x|y)
        T = self.T = tuple(t for j,t in enumerate(raw) if not (bad>>j)&1)
        self.index = ix = {t:j for j,t in enumerate(T)}
        self.seed = mask(ix[s] for s in S)
        allT = self.all = (1<<len(T))-1
        contains = {a:mask(j for j,t in enumerate(T) if t & (1<<a)) for a in labels}
        move = [allT & ~reduce(or_,(contains[a] for a in bits(t)),0) for t in T]

        # A P6 using both disjoint new representatives must use their edge.
        # Removing its two ends leaves anticomplete segments totalling four.
        pattern = pattern_getter(T)
        forbid = {}
        for a in range(3):
            for A,x,cover in seg[a]:
                for B,y,_ in seg[4-a]:
                    if cover&B:
                        continue
                    p,q = pattern(A|B,x), pattern(A|B,y)
                    if p and q:
                        forbid[p] = forbid.get(p,0)|q
                        forbid[q] = forbid.get(q,0)|p
        for p,q in forbid.items():
            for j in bits(p):
                move[j] &= ~q
        self.move = [m|(1<<j) for j,m in enumerate(move)]
        self.safe1 = [allT & ~mask(j for j,t in enumerate(T) if t==s or not t&s) for s in S]
        self.C = C = list(combinations_with_replacement(range(n),3))
        self.base = [self.safe1[i]&self.safe1[j]&self.safe1[k] for i,j,k in C]
        ci = {c:j for j,c in enumerate(C)}
        self.cube = np.array([ci[tuple(sorted((i,j,k)))] for i in range(n)
                              for j in range(n) for k in range(n)]).reshape(n,n,n)
        self.tri = tuple(np.array(z) for z in zip(*C))
        self.N = [list(bits(a | (1<<i))) for i,a in enumerate(adj)]

    def solve(self, allowed=None, early=False):
        if allowed is None:
            allowed = self.all
        F = [v&allowed for v in self.base]
        hist = []
        while True:
            hist.append((sum(v.bit_count() for v in F),sum(bool(v) for v in F)))
            if early and not all(F):
                return F,hist
            cache = {0:0}
            def expand(v):
                if v not in cache:
                    cache[v] = reduce(or_,(self.move[j] for j in bits(v)),0)
                return cache[v]
            X = np.array([expand(v) for v in F],dtype=object)[self.cube]
            for ax in range(3):
                Y = np.moveaxis(X,ax,0)
                X = np.moveaxis(np.stack([np.bitwise_and.reduce(Y[nb],axis=0)
                                           for nb in self.N]),0,ax)
            G = [v&w for v,w in zip(F,X[self.tri].tolist())]
            if G == F:
                return F,hist
            F = G

    def representative(self,t):
        i = self.U.bit_length()
        return t | mask(range(i,i+3-t.bit_count()))

def clique(q):
    return tuple(7<<(3*i) for i in range(q))

def petersen(twins):
    if twins:
        return tuple(mask((i,j,5+i)) for i in range(5) for j in range(5) if i!=j)
    return tuple(mask((i,j,5+k)) for k,(i,j) in enumerate(combinations(range(5),2)))
'''
(work / "engine.py").write_text(source)
print("Engine:", work / "engine.py", flush=True)
exec(compile(source, str(work / "engine.py"), "exec"))

from time import monotonic
for name,S in [("three disjoint",clique(3)), ("four disjoint",clique(4)),
               ("four disjoint + transversal",clique(4)+(mask((0,3,6)),)),
               ("Petersen, private padding",petersen(False)),
               ("ten-label survivor",petersen(True))]:
    start = monotonic()
    g = Game(S)
    F,h = g.solve()
    seedF,sh = g.solve(g.seed)
    print(name, "seed paths",g.pathcounts,"traces",len(g.T),
          "directed trace moves incl passes",sum(v.bit_count() for v in g.move),
          "placements",len(g.C),"abstract (states,nonempty)",h,
          "concrete",sh,flush=True)
    opt = [(v.bit_count(),c,v) for c,v in zip(g.C,F) if not v&g.seed]
    if opt:
        sz,c,v = min(opt)
        print("smallest fiber with no seed survivor:",sz,
              "cops",[list(bits(g.S[i])) for i in c],
              "first traces",[list(bits(g.T[i])) for i in list(bits(v))[:8]],flush=True)
        if sz:
            assert not all(g.solve(g.all & ~v,early=True)[0])
    print("seconds",round(monotonic()-start,2),flush=True)
```
