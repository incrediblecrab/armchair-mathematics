```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import networkx as nx

def edge(u, v):
    return min(u,v), max(u,v)

@lru_cache(maxsize=128)
def line_pairs(E):
    L = nx.line_graph(nx.Graph(E))
    ix = {e:i for i,e in enumerate(E)}
    return [(ix[edge(*a)],ix[edge(*b)],d)
            for a in L
            for b,d in nx.single_source_shortest_path_length(L,a,cutoff=2).items()
            if ix[edge(*a)] < ix[edge(*b)]]

def valid(D):
    E = tuple(sorted(D))
    w = [D[e] for e in E]
    return all(w[i]!=w[j] or (d==2 and w[i]<2) for i,j,d in line_pairs(E))

perms = [a+b for a in permutations(range(2)) for b in permutations(range(2,6))]

def diamond(D,u,v,q):
    old = edge(u,v)
    c = D[old]
    x,a,y,b = range(q,q+4)
    F = [edge(i,j) for i,j in [(x,a),(x,b),(x,u),(y,a),(y,b),(y,v),(a,b)]]
    t = (1,4,0,2,1,0,0) if c<2 else (1,0,2,0,1,2,3)
    X,Y = [{k for e,k in D.items() if e!=old and z in e and k>=2} for z in (u,v)]
    p = next(p for p in perms if p[t[2]]==c and
             not X.intersection((p[t[0]],p[t[1]])) and
             not Y.intersection((p[t[3]],p[t[4]])))
    N = D.copy()
    del N[old]
    assert not set(F).intersection(N)
    N.update(zip(F,(p[i] for i in t)))
    return N

# Test actual spliced line graphs for every pair of exterior root palettes.
# Also test each feasible color on every single second-layer edge in turn:
# an edge-color conflict involves just one pair, so these tests need not
# enumerate simultaneous colors on multiple second-layer edges.
for c in (0,2):
    colors = [k for k in range(6) if k!=c]
    palettes = [s for n in range(3) for s in combinations(colors,n)]
    profiles = second = 0
    for X in palettes:
        for Y in palettes:
            if set(X).intersection(Y,range(2,6)):
                continue
            D = {(0,1):c}
            arms = []
            for root,S in enumerate((X,Y)):
                for j,k in enumerate(S):
                    z = 2+2*root+j
                    arms.append(z)
                    D[edge(root,z)] = k
            assert valid(D)
            N = diamond(D,0,1,20)
            assert valid(N)
            profiles += 1
            for z in arms:
                for k in range(6):
                    extra = {edge(z,6):k}
                    if valid(D|extra):
                        assert valid(N|extra)
                        second += 1
    print("old color",c,"root profiles",profiles,"single second-layer extensions",second)

def cycle(o,n):
    return [edge(o+i,o+(i+1)%n) for i in range(n)]

E = cycle(0,15)+[(0,3),(5,8),(10,13),(4,9),(14,25),(36,47)]
cuts = []
for h in range(3):
    o = 15+11*h
    E += cycle(o,11)+[(1+5*h,o+2),(2+5*h,o+7),(o+1,o+8)]
    cuts += [(o+a,o+b) for a,b in [(0,5),(3,9),(4,6)]]
E = tuple(sorted(E+cuts))
word = "143051301302150310140513024310210312010104310210312010102431021031201010"
assert len(E)==len(set(E))==len(word)==72
D = dict(zip(E,map(int,word)))
assert valid(D)
L = nx.line_graph(nx.Graph(E))
dist = {edge(*u):{edge(*v):d for v,d in ds.items()}
        for u,ds in nx.all_pairs_shortest_path_length(L)}
print("base (class size, minimum within-class line distance), colors 0..5:",
      [(sum(v==c for v in D.values()),
        min(dist[e][f] for e,f in combinations([e for e in E if D[e]==c],2)))
       for c in range(6)])
hist = Counter()
for mask in range(1<<9):
    N = D
    for j,(u,v) in enumerate(cuts):
        if mask>>j & 1:
            N = diamond(N,u,v,48+4*j)
    k = mask.bit_count()
    assert len(N)==72+6*k and len({v for e in N for v in e})==48+4*k
    assert valid(N)
    hist[k] += 1
print("checked designated expansions by number of diamonds:",sorted(hist.items()))
print("all-nine sorted-edge word:",''.join(str(N[e]) for e in sorted(N)))
```
