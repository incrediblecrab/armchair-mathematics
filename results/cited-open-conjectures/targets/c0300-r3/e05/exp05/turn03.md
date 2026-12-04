```python
from itertools import combinations
from collections import Counter
import networkx as nx

Q = nx.Graph()
for i in range(7):
    Q.add_edges_from([(i,(i+1)%7), (i,7+i), (7+i,7+(i+2)%7)])
Q.remove_node(9)
Q.remove_edge(0,1)

H = Q.copy()
H.remove_node(8)
survivors = [
    [(1,2),(0,1,7),(10,11,13)],
    [(1,2),(0,1,10),(7,11,13)],
    [(1,2),(0,7,11),(1,10,13)],
]
for ts in survivors:
    # Contract each claw to its center, discarding parallel edges.
    M = H.copy()
    for c,t in zip((14,15,16),ts):
        M.add_edges_from((c,u) for u in t)
    triples = list(combinations(H,3))
    forced = []
    for i,j in combinations(range(3),2):
        untouched = next((s for s in triples if set(s).isdisjoint(ts[i]+ts[j])
                          and all(not H.has_edge(x,y) for x,y in combinations(s,2))), None)
        assert untouched is not None
        forced.append((14+i,14+j))
    before = nx.check_planarity(M)[0]
    M.add_edges_from(forced)
    planar,K = nx.check_planarity(M,counterexample=True)
    print("disjoint",ts,"contracted planar (without/with forced edges)",before,planar)
    if not planar:
        print("  Kuratowski branch vertices",sorted(x for x in K if K.degree(x)>2))

def mask(s):
    return sum(1<<i for i in s)

def independent_sets(G):
    sets = [0]
    for v in sorted(G):
        n = mask(G[v])
        sets += [s | (1<<v) for s in sets if not n&s]
    return sets

# If the shared pair touches the core, planarity separates it from the
# disjoint claw outside the core. These ten vertices work for every completion.
core4 = (4,6,8,12)
assert mask(core4) in independent_sets(Q)
assert set(core4).isdisjoint((0,7,1,2,11))
print("shared pair attached: universal ten-set",core4+(18,19,15,22,23,24))

# If the shared pair does not touch the core, only the three mandatory
# core edges remain. Enumerate every labeled leaf-edge subset, without
# assuming planarity. For each surviving outer independent set X its exact
# best extension has size |X| + alpha(Q minus the core neighbors of X).
O = nx.Graph()
C = (14,15,16)
leaves = tuple(range(17,25))
for c,ls in zip(C,[(17,18,19),(17,20,21),(22,23,24)]):
    O.add_edges_from((c,x) for x in ls)
coreIS = independent_sets(Q)
outerIS = independent_sets(O)
for da in [(22,23,22),(22,23,23),(22,23,24)]:
    A = list(zip((1,2,11),da))
    G = nx.compose(Q,O)
    G.add_edges_from(A)
    E = [(x,y) for x,y in combinations(leaves,2)
         if not (set(G[x]) & set(G[y])) and max(G.degree(x),G.degree(y))<3]
    rows = []
    for s in outerIS:
        banned = mask(p for p,d in A if s & (1<<d))
        top = max((m for m in coreIS if not m&banned),key=int.bit_count)
        rows.append((s.bit_count()+top.bit_count(),s,top))
    rows.sort()
    kills = [sum(1<<i for i,(_,s,_) in enumerate(rows) if s&mask(e)==mask(e)) for e in E]
    adj = {x:mask(G[x]) for x in G}
    hist = Counter()
    planar_small = Counter()
    sample = {}
    def visit(start,alive,sel):
        val,s,top = rows[alive.bit_length()-1]
        hist[val] += 1
        if val<=9 or (val==10 and val not in sample and nx.is_connected(G)):
            planar = nx.check_planarity(G)[0]
            if val<=9 and planar:
                planar_small[val] += 1
            if planar and val not in sample:
                sample[val]=(sel,[x for x in G if (s|top)>>x&1])
        for k in range(start,len(E)):
            x,y = E[k]
            if adj[x].bit_count()==3 or adj[y].bit_count()==3 or adj[x]&adj[y]:
                continue
            adj[x] ^= 1<<y
            adj[y] ^= 1<<x
            G.add_edge(x,y)
            visit(k+1,alive & ~kills[k],sel+(E[k],))
            G.remove_edge(x,y)
            adj[x] ^= 1<<y
            adj[y] ^= 1<<x
    visit(0,(1<<len(rows))-1,())
    print("shared unattached",A,"alpha histogram before planarity",sorted(hist.items()),
          "planar alpha<=9",dict(planar_small),"near/witness",sample)
```
