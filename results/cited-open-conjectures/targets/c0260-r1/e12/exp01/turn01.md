```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose4

def edge(u, v):
    return (min(u, v), max(u, v))

def edges(G):
    return sorted(edge(u, v) for u, v in G.edges())

def checked(E, coloring):
    assert set(E) == coloring.keys()
    used = [set() for _ in range(6)]
    for (a, b), c in coloring.items():
        assert 0 <= c < 6 and a not in used[c] and b not in used[c]
        used[c].update((a, b))
    for c in range(2, 6):
        assert all(coloring[a,b] == c for a,b in E if a in used[c] and b in used[c])

H = nx.Graph()
for o, n in [(0,15),(15,11),(26,11),(37,11)]:
    H.add_edges_from((o+i,o+(i+1)%n) for i in range(n))
H.add_edges_from([(0,3),(5,8),(10,13),(4,9),(14,25),(36,47)])
for h in range(3):
    o = 15+11*h
    H.add_edges_from([(1+5*h,o+2),(2+5*h,o+7)])
    H.add_edges_from((o+a,o+b) for a,b in [(1,8),(0,5),(3,9),(4,6)])
hc = dict(zip(edges(H), map(int,"143051301302150310140513024310210312010104310210312010102431021031201010"), strict=True))
checked(edges(H), hc)
assert len(H)==48 and all(d==3 for _,d in H.degree())

P = nx.petersen_graph()
small = [("P", P)]
# Petersen dot products. The deleted vertices on the first Petersen are 0,1;
# the first cut edge on the second Petersen is 0,1. Both choices are
# without loss by edge transitivity. Second-copy vertex labels are offset by 10.
for f in edges(P):
    if set(f) & {0,1}:
        continue
    for A in permutations(sorted(set(P[0])-{1})):
        for B in permutations(sorted(set(P[1])-{0})):
            D = P.copy()
            D.remove_nodes_from([0,1])
            Q = nx.relabel_nodes(P,{i:i+10 for i in P})
            Q.remove_edges_from([(10,11),tuple(i+10 for i in f)])
            D = nx.compose(D,Q)
            D.add_edges_from(zip(A,(10,11)))
            D.add_edges_from(zip(B,tuple(i+10 for i in f)))
            if not any(nx.is_isomorphic(D,G) for _,G in small):
                small.append(((f,A,B),D))
assert len(small)==3
print("Small sides: Petersen and the two nonisomorphic dot products", [tag for tag,_ in small])

class Fragment:
    def __init__(self,G,v):
        self.roots = sorted(G[v])
        S = G.copy()
        S.remove_node(v)
        self.inside = edges(S)
        self.stubs = [edge(r,-i-1) for i,r in enumerate(self.roots)]
        S.add_edges_from(self.stubs)
        self.E = edges(S)
        self.I = {e:i for i,e in enumerate(self.E)}
        self.s = Glucose4()
        self.cache = {}
        for e in self.E:
            X = [self.var(e,c) for c in range(6)]
            self.s.add_clause(X)
            for x,y in combinations(X,2):
                self.s.add_clause([-x,-y])
        for e,f in combinations(self.E,2):
            adjacent = bool(set(e)&set(f))
            if adjacent or any(S.has_edge(a,b) for a in e for b in f):
                for c in range(0 if adjacent else 2,6):
                    self.s.add_clause([-self.var(e,c),-self.var(f,c)])
    def var(self,e,c):
        return 1+6*self.I[e]+c
    def solve(self,colors,forbid):
        key = colors,forbid
        if key not in self.cache:
            A = [self.var(e,c) for e,c in zip(self.stubs,colors)]
            for r,F in zip(self.roots,forbid):
                A.extend(-self.var(e,c) for e in self.inside if r in e for c in F)
            out = None
            if self.s.solve(assumptions=A):
                M = set(self.s.get_model())
                out = {e:next(c for c in range(6) if self.var(e,c) in M) for e in self.E}
                checked(self.E,out)
                assert all(out[e]==c for e,c in zip(self.stubs,colors))
                assert all(out[e] not in F for r,F in zip(self.roots,forbid) for e in self.inside if r in e)
            self.cache[key] = out
        return self.cache[key]

def relabel(colors):
    # Canonicalize while keeping ordinary and induced colors separate.
    order = list(dict.fromkeys((*colors,*range(6))))
    inv = [x for x in order if x<2]+[x for x in order if x>=2]
    return tuple(inv.index(c) for c in colors),inv

def strong_forbid(C):
    # In the original host, every induced color on any of the three
    # deleted-star edges is absent on ALL internal root edges: distance <=2.
    # Restricting the small fragment to those induced colors at its roots
    # thus works uniformly for every host coloring with this stub pattern.
    return (tuple(c for c in range(2,6) if c not in C),)*3

for tag,G in small:
    counts,uniform = Counter(),Counter()
    example = None
    for v in sorted(G):
        F = Fragment(G,v)
        for u in sorted(H):
            left = sorted(H[u])
            internal = {e:c for e,c in hc.items() if u not in e}
            for p in permutations(left):
                raw = tuple(hc[edge(u,r)] for r in p)
                C,inv = relabel(raw)
                answer = F.solve(C,strong_forbid(C))
                kind = "uniform"
                if answer is None:
                    forbidden = tuple(tuple(sorted(inv.index(c) for c in
                        {internal[e] for e in internal if r in e and internal[e]>=2})) for r in p)
                    answer = F.solve(C,forbidden)
                    kind = "specific" if answer is not None else "unresolved"
                counts[kind] += 1
                if answer is None:
                    if counts[kind]==1:
                        print("First unresolved fixed host coloring:",tag,u,v,p)
                    continue
                joined = dict(internal)
                joined.update({(48+a,48+b):inv[answer[a,b]] for a,b in F.inside})
                joined.update({(r,48+t):c for r,t,c in zip(p,F.roots,raw)})
                assert len(joined)==3*(48+len(G)-2)//2
                checked(joined,joined)
                if example is None:
                    J = nx.Graph()
                    J.add_edges_from(joined)
                    L = nx.line_graph(J)
                    D = {edge(*e):{edge(*f):d for f,d in ds.items()}
                         for e,ds in nx.all_pairs_shortest_path_length(L)}
                    minima = [min((D[e][f] for e,f in combinations(
                        [e for e in joined if joined[e]==c],2)),default=None) for c in range(6)]
                    example = (u,v,p,F.roots,''.join(str(joined[e]) for e in sorted(joined)),
                               tuple(Counter(joined.values())[c] for c in range(6)),minima)
        for types in product((0,2),repeat=3):
            if types==(0,0,0):
                continue
            C = tuple(t+types[:i].count(t) for i,t in enumerate(types))
            uniform[F.solve(C,strong_forbid(C)) is not None] += 1
        F.s.delete()
    print("Side",tag,"all labeled 48-base joins",dict(counts),
          "uniform star templates SAT by vertex and ordered type pattern",dict(uniform))
    print("Example: host deletion, small deletion, ordered host roots, ordered small roots, "
          "lex edge coloring, sizes, line-distance minima:",example)
```
