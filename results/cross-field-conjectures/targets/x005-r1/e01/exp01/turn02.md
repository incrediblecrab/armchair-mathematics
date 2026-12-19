```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Same hypothesis and arenas. Check whether a non-triangle labeling could
# nevertheless beat every two-state controller, rather than assuming it cannot.
V = "s a1 a2 p a3 a4 x a5 c1 y b4 z b5 c2 b3 b2 b1 T".split()
G0 = dict(zip(V, map(tuple, [
    ["a1","a2"], ["a3"], ["p","a4"], ["a3"], ["x"], ["x"],
    ["a5","b4"], ["c1"], ["y","b4"], ["b3"], ["z"], ["b5","b1","b2"],
    ["c2"], ["b3","b2"], ["b1"], ["T"], ["T"], []
])))
P = [tuple(s.split()) for s in ("s a1 a3 x","s a2 p a3 x","s a2 a4 x")]
A = ("c1","c2")
fixed = [(0,0),(0,1),(1,1)]  # successor indices, as in Figure 3
protected = {("x","a5"),("a5","c1"),("x","b4"),("b4","z"),("z","b5"),("b5","c2")}

def graphs():
    yield None, G0
    post = V[V.index("x")+1:]
    for u in post:
        if u in A: continue
        back = {u}
        for v in reversed(V):
            if any(w in back for w in G0[v]): back.add(v)
        for old in G0[u]:
            if (u,old) in protected: continue
            for w in post:
                if w == old or w in back: continue
                G = G0.copy()
                G[u] = tuple(dict.fromkeys(w if t == old else t for t in G0[u]))
                yield (u,old,w), G

class CNF:
    def __init__(self):
        self.p = IDPool()
        self.f = []
        self.one = self.p.id()
        self.f.append([self.one])
        self.ors = {}
    def OR(self, terms):
        k = tuple(sorted(set(terms)))
        if not k: return -self.one
        if len(k)==1: return k[0]
        if k not in self.ors:
            b = self.ors[k] = self.p.id()
            self.f.append([-b,*k])
            self.f.extend([b,-x] for x in k)
        return self.ors[k]
    def AND(self, terms): return -self.OR(-x for x in terms)
    def mux(self,q,a,b):
        y = self.p.id()
        self.f.extend([[q,-y,a],[q,y,-a],[-q,-y,b],[-q,y,-b]])
        return y

def test(edit,G):
    def extend(path):
        u = path[-1]
        if u=="T":
            yield path
        else:
            for v in G[u]:
                yield from extend(path+(v,))
    paths = [(i,h) for i,p in enumerate(P) for h in extend(p)]
    L = CNF()
    X = {(v,c):L.p.id() for v in V for c in range(4)}
    for v in V:
        for c,d in combinations(range(4),2): L.f.append([-X[v,c],-X[v,d]])
    for c in range(4):
        xs = [X[v,c] for v in V]
        L.f.append(xs)
        L.f.extend(CardEnc.atmost(xs,2,vpool=L.p,encoding=EncType.seqcounter).clauses)
        if c:
            for j,v in enumerate(V):
                L.f.append([-X[v,c]]+[X[t,c-1] for t in V[:j]])
    complete = [L.AND(L.OR(X[v,c] for v in h) for c in range(4)) for i,h in paths]
    def compatible(h,policy):
        return all(u not in A or G[u][policy[A.index(u)]]==v for u,v in zip(h,h[1:]))
    safe = {(i,a):L.AND(-complete[n] for n,(j,h) in enumerate(paths)
                         if i==j and compatible(h,a))
            for i in range(3) for a in product(range(2),repeat=2)}
    for i,a in enumerate(fixed): L.f.append([safe[i,a]])
    # If two prefixes share a safe positional suffix policy, two states suffice:
    # write the desired policy index on entry to a1, p, or a4 and retain it.
    for i,j in combinations(range(3),2):
        for a in product(range(2),repeat=2): L.f.append([-safe[i,a],-safe[j,a]])

    # Independent unrestricted two-state synthesis: each update is a pair of
    # bits indexed by the FULL edge, each move a pair indexed by Adam's vertex.
    C = CNF()
    U = {(u,v):(C.p.id(),C.p.id()) for u in V for v in G[u]}
    N = {u:(C.p.id(),C.p.id()) for u in A}
    @lru_cache(None)
    def state(h):
        if len(h)==1: return -C.one
        return C.mux(state(h[:-1]),*U[h[-2:]])
    @lru_cache(None)
    def action(h): return C.mux(state(h),*N[h[-1]])
    admit = [C.AND(action(h[:j+1]) if v==G[u][1] else -action(h[:j+1])
                   for j,(u,v) in enumerate(zip(h,h[1:])) if u in A) for _,h in paths]

    nblocks = 0
    with Solver(name="g4",bootstrap_with=L.f) as labels, Solver(name="g4",bootstrap_with=C.f) as ctrls:
        while labels.solve():
            m = set(labels.get_model())
            fs = [tuple(v for v in V if X[v,c] in m) for c in range(4)]
            losing = {k for k,(_,h) in enumerate(paths) if all(set(h)&set(f) for f in fs)}
            assert losing == {k for k,l in enumerate(complete) if l in m}
            assert all(not compatible(paths[k][1],fixed[paths[k][0]]) for k in losing)
            if not ctrls.solve(assumptions=[-admit[k] for k in sorted(losing)]):
                print("CANDIDATE",edit,"colors",fs,"Eve-winning paths", [paths[k][1] for k in sorted(losing)],flush=True)
                return "counterexample",nblocks
            cm = set(ctrls.get_model())
            allowed = []
            for k,(_,h) in enumerate(paths):
                q,ok = 0,True
                for u,v in zip(h,h[1:]):
                    if u in A and G[u][int(N[u][q] in cm)]!=v: ok=False
                    q = int(U[u,v][q] in cm)
                assert ok == (admit[k] in cm)
                if ok: allowed.append(k)
            assert allowed and losing.isdisjoint(allowed)
            # Every future candidate must defeat this exact two-state strategy.
            labels.add_clause(sorted({complete[k] for k in allowed}))
            nblocks += 1
        return ("static policies suffice" if not nblocks else "adaptive search exhausted"), nblocks

results = Counter()
for edit,G in graphs():
    result = test(edit,G)
    results[result] += 1
    print(edit or "base",result,flush=True)
    if result[0]=="counterexample": break
print("GRAPH COUNTS:",dict(results),flush=True)
```
