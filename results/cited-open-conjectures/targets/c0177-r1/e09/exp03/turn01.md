```python
import itertools
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

rad = (1, 1, 2, 3)
abc = "ABCD"
internal = [(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(6,8),(8,5)] + [(v,v+5) for v in range(5)]

def cover(k):
    s = lambda i: 1-i if i in (0,1) else i
    G = nx.Graph()
    for i in range(k):
        G.add_edges_from((10*i+u,10*i+v) for u,v in internal)
        G.add_edge(10*i+1, 10*((i+1)%k))
        G.add_edge(10*i+6, 10*s((s(i)+1)%k)+9)
    assert nx.is_connected(G) and all(d == 3 for _,d in G.degree())
    return G

def cnf(G):
    f = []
    lit = lambda v,c: 4*v+c+1
    for v in sorted(G):
        f.append([lit(v,c) for c in range(4)])
        f.extend([-lit(v,c),-lit(v,d)] for c,d in itertools.combinations(range(4),2))
        for w,h in nx.single_source_shortest_path_length(G,v,cutoff=3).items():
            if w > v:
                f.extend([-lit(v,c),-lit(w,c)] for c in range(4) if h <= rad[c])
    return f

def read_model(S,n):
    m = set(S.get_model())
    return tuple(next(c for c in range(4) if 4*v+c+1 in m) for v in range(n))

def check(k,words):
    G = cover(k)
    a = "".join(words)
    assert len(a) == len(G)
    mins = tuple(min(nx.shortest_path_length(G,u,v)
                     for u,v in itertools.combinations([t for t in G if a[t]==c],2))
                 for c in abc)
    assert all(x>y for x,y in zip(mins,rad))
    return mins

O = nx.Graph(internal)
dist = dict(nx.all_pairs_shortest_path_length(O))
def profile(model,ports):
    return tuple(min([rad[c]]+[dist[p][v] for v in O if model[v]==c])
                 for p in ports for c in range(4))

types = Counter()
with Solver(name="g3",bootstrap_with=cnf(O)) as S:
    while S.solve():
        a = read_model(S,10)
        types[profile(a,(0,9)),profile(a,(1,6))] += 1
        S.add_clause([-(4*v+c+1) for v,c in enumerate(a)])
L = sorted({l for l,r in types})
R = sorted({r for l,r in types})
ok = lambda r,l: all(x+y>=s for x,y,s in zip(r,l,rad*2))
Mones = sum(ok(r,l)*nr*nl for r,nr in Counter(r for l,r in types).items()
            for l,nl in Counter(l for l,r in types).items())
print("O colourings, joint types, left types, right types, M ones on joint types:",
      sum(types.values()),len(types),len(L),len(R),Mones)

for k in (7,9,11):
    G = cover(k)
    f = cnf(G)
    with Solver(name="g3",bootstrap_with=f) as S:
        assert S.solve(), ("unrestricted UNSAT candidate",k)
        # A repeated ordinary sheet, with one ordinary sheet between its copies,
        # would allow insertion of that two-sheet segment arbitrarily many times.
        for j in range(10):
            for c in range(4):
                x,y = 4*(30+j)+c+1,4*(50+j)+c+1
                S.add_clause([-x,y])
                S.add_clause([x,-y])
        sat = S.solve()
        print("k, full CNF clauses, admits sheet 3 = sheet 5:",k,len(f),sat)
        if sat:
            a = read_model(S,10*k)
            words = ["".join(abc[c] for c in a[10*i:10*i+10]) for i in range(k)]
            print("sheet words from 0:",*words)
            print("minimum distances for 0,1,2 insertions:",
                  [check(k+2*t,words[:5]+words[3:5]*t+words[5:]) for t in range(3)])
            break
```
