```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import inf, prod
import networkx as nx
from pysat.solvers import Glucose3

def adjacency(n, edges):
    a = [0] * n
    for u, v in edges:
        assert u != v and not (a[u] >> v & 1)
        a[u] |= 1 << v
        a[v] |= 1 << u
    return tuple(a)

@lru_cache(None)
def canon(a):
    def search(P):
        while True:
            masks = [sum(1 << v for v in cell) for cell in P]
            Q = []
            for cell in P:
                buckets = defaultdict(list)
                for v in cell:
                    buckets[tuple((a[v] & m).bit_count() for m in masks)].append(v)
                Q.extend(tuple(buckets[k]) for k in sorted(buckets))
            if len(Q) == len(P):
                break
            P = Q
        choices = [(len(cell), i) for i, cell in enumerate(P) if len(cell) > 1]
        if not choices:
            order = [cell[0] for cell in P]
            return tuple(sum(((a[u] >> v) & 1) << j for j, v in enumerate(order))
                         for u in order)
        _, i = min(choices)
        cell = P[i]
        return min(search(P[:i] + [(v,), tuple(w for w in cell if w != v)] + P[i+1:])
                   for v in cell)
    return search([tuple(range(len(a)))])

def edges(a):
    return [(u, v) for u, v in combinations(range(len(a)), 2) if a[u] >> v & 1]

def ports(a):
    return (0, 0, 0) if len(a) == 1 else tuple(
        v for v, m in enumerate(a) if m.bit_count() == 2)

# A nontrivial bridgeless subcubic block has no cut vertex. Generate all
# open ear decompositions, including length-one ears (missing chords).
layer = {canon(adjacency(n, [(i, (i+1) % n) for i in range(n)]))
         for n in range(3, 11)}
inventory = {(0,)}
while layer:
    inventory.update(layer)
    nxt = set()
    for a in layer:
        n, E = len(a), edges(a)
        for u, v in combinations(ports(a), 2):
            for t in range(11-n):
                if not t and a[u] >> v & 1:
                    continue
                path = [u, *range(n, n+t), v]
                nxt.add(canon(adjacency(n+t, E + list(zip(path, path[1:])))))
    layer = nxt
atlas = {canon(adjacency(len(g), g.edges())) for g in nx.graph_atlas_g()
         if len(g) >= 3 and all(d in (2, 3) for _, d in g.degree())
         and nx.is_connected(g) and not list(nx.bridges(g))}
assert atlas == {a for a in inventory if 3 <= len(a) <= 7}
inventory = sorted(inventory, key=lambda a: (len(a), a))
print("Inventory: (order, {number of stubs: nonisomorphic blocks})", flush=True)
for n in sorted({len(a) for a in inventory}):
    print(n, dict(sorted(Counter(len(ports(a)) for a in inventory if len(a)==n).items())))
print("Total including singleton:", len(inventory), flush=True)

class Local:
    def __init__(self, a):
        self.P = ports(a)
        I = edges(a)
        self.stub = list(range(len(I), len(I)+len(self.P)))
        self.E = I + [(v, len(a)+i) for i, v in enumerate(self.P)]
        m = self.m = len(self.E)
        self.at = [[] for _ in range(len(a)+len(self.P))]
        for e, (u, v) in enumerate(self.E):
            self.at[u].append(e)
            self.at[v].append(e)
        adj = [set(self.at[u] + self.at[v]) - {e} for e, (u,v) in enumerate(self.E)]
        F = []
        for e in range(m):
            xs = [self.x(e,c) for c in range(6)]
            F.append(xs)
            F.extend([-x,-y] for x,y in combinations(xs,2))
            o = self.o(e)
            F.extend([[-o,xs[0],xs[1]],[-xs[0],o],[-xs[1],o]])
            near = adj[e].union(*(adj[f] for f in adj[e]))
            for f in near:
                if f > e:
                    F.extend([-self.x(e,c),-self.x(f,c)]
                             for c in range(0 if f in adj[e] else 2, 6))
        for v in range(len(a)):
            os = [self.o(e) for e in self.at[v]]
            F.append([-self.d(v), *os])
            F.extend([-o,self.d(v)] for o in os)
        self.F = F
        self.solver = Glucose3(bootstrap_with=F)
        self.word = None

    def x(self,e,c): return 6*e+c+1
    def o(self,e): return 6*self.m+e+1
    def d(self,v): return 7*self.m+v+1

    def ok(self, A):
        if not self.solver.solve(assumptions=A):
            self.word = None
            return False
        M = {v for v in self.solver.get_model() if v > 0}
        assert all((abs(v) in M) == (v > 0) for v in A)
        word = [next(c for c in range(6) if self.x(e,c) in M) for e in range(self.m)]
        # Independent endpoint-form verification, not using the line-graph CNF.
        for v, inc in enumerate(self.at):
            assert len({word[e] for e in inc}) == len(inc)
            if len(inc) == 3:
                assert (self.d(v) in M) == any(word[e]<2 for e in inc)
        for e,(u,v) in enumerate(self.E):
            assert (self.o(e) in M) == (word[e]<2)
            X = {word[f] for f in self.at[u] if f != e and word[f]>=2}
            Y = {word[f] for f in self.at[v] if f != e and word[f]>=2}
            assert X.isdisjoint(Y)
        self.word = ''.join(map(str,word))
        return True

    def evaluate(self, parent, effects, witness=False):
        A = []
        slots = [j for j in range(len(self.P)) if j != parent]
        assert len(slots) == len(effects)
        for j,(w,r) in zip(slots,effects):
            e, v = self.stub[j], self.P[j]
            if not w:
                A.append(-self.o(e))
            if r == 1:          # Child s=2: not all three local edges strong.
                A.append(self.d(v))
            elif r == 2:        # Child s=infinity: bridge must be ordinary.
                A.append(self.o(e))
        if parent is None:
            return self.ok(A)
        e, v = self.stub[parent], self.P[parent]
        others = [f for f in self.at[v] if f != e]
        assert len(others) == 2
        w = self.ok(A + [self.x(e,0)])
        ordinary_word = self.word
        for s, extra in [(0,[self.o(f) for f in others]), (1,[self.d(v)]), (2,[])]:
            if self.ok(A + [self.x(e,2)] + extra):
                break
        else:
            s = inf
        return ((w,s),ordinary_word,self.word) if witness else (w,s)

def effect(sig):
    w,s = sig
    return (w, 0 if s <= 1 else 1 if s == 2 else 2)

# A recipe is (core adjacency masks, parent port index, child recipes in
# increasing order of the other port indices). Costs exclude the dummy leaf.
best = {}
cache = {}
round_no = 0
while True:
    round_no += 1
    groups = defaultdict(list)
    for sig in best:
        groups[effect(sig)].append(sig)
    cheapest = {k:min(ss, key=lambda s:(best[s][0],s)) for k,ss in groups.items()}
    new = best.copy()
    outcomes = Counter()
    for a in inventory:
        P = ports(a)
        if not P or (len(P)>1 and not best):
            continue
        L = Local(a)
        for p in range(len(P)):
            for es in product(sorted(groups), repeat=len(P)-1):
                key = (a,p,es)
                if key not in cache:
                    cache[key] = L.evaluate(p,es)
                sig = cache[key]
                outcomes[sig] += prod(len(groups[k]) for k in es)
                kids = [best[cheapest[k]] for k in es]
                size = len(a) + sum(k[0] for k in kids)
                if sig not in new or size < new[sig][0]:
                    new[sig] = (size,(a,p,tuple(k[1] for k in kids)))
        L.solver.delete()
    print("Round", round_no, "minimum sizes", {s:new[s][0] for s in sorted(new)},
          "rooted transition counts", dict(sorted(outcomes.items())), flush=True)
    if {s:x[0] for s,x in new.items()} == {s:x[0] for s,x in best.items()}:
        break
    best = new

def expand(tree):
    E = []
    nv = 0
    def visit(t):
        nonlocal nv
        a,p,kids = t
        off = nv
        nv += len(a)
        E.extend((off+u,off+v) for u,v in edges(a))
        children = iter(kids)
        for j,v in enumerate(ports(a)):
            if j != p:
                E.append((off+v, visit(next(children))))
        assert next(children,None) is None
        return None if p is None else off+ports(a)[p]
    visit(tree)
    return adjacency(nv,E)

for sig,(size,tree) in sorted(best.items()):
    a = expand(tree)
    assert len(a) == size and len(ports(a)) == 1
    L = Local(a)
    check,ow,sw = L.evaluate(0,(),witness=True)
    assert check == sig
    print("Smallest lobe", sig, "edge order", L.E, "ordinary/min-strong words", ow,sw)
    L.solver.delete()

roots,fail = Counter(),Counter()
bad = None
for a in inventory:
    L = Local(a)
    k = len(ports(a))
    for es in product(sorted(groups), repeat=k):
        multiplicity = prod(len(groups[t]) for t in es)
        roots[len(a)] += multiplicity
        if not L.evaluate(None,es):
            fail[len(a)] += multiplicity
            kids = [best[cheapest[t]] for t in es]
            size = len(a) + sum(x[0] for x in kids)
            if bad is None or size < bad[0]:
                bad = size,(a,None,tuple(x[1] for x in kids))
    L.solver.delete()
print("Root assignments by core order", dict(sorted(roots.items())))
print("Failed root assignments by core order", dict(sorted(fail.items())))
print("Ordered singleton triples", roots[1], "failed", fail[1], flush=True)
if bad is not None:
    a = expand(bad[1])
    assert not ports(a) and all(v.bit_count()==3 for v in a)
    L = Local(a)
    assert not L.ok([])
    print("Unrestricted UNSAT cubic candidate:", len(a), "vertices; edges", L.E)
    L.solver.delete()
```
