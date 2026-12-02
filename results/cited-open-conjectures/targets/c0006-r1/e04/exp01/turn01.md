```python
from itertools import combinations, product, pairwise
from functools import cache
from collections import Counter
import networkx as nx

bits = "000011111111111110001000000001111111111110011111111111110101000011111111111111111111111111101010010001111111111000101111111111101011110111110000000111111000111111111000011111110111111111001111111000011110001111001010010101010000000"
assert len(bits) == 231
red = [[False]*22 for _ in range(22)]
for (u,v), b in zip(combinations(range(22),2), bits, strict=True):
    red[u][v] = red[v][u] = b == "1"

def census(vertices, order, colour):
    return sum(all(red[t[i]][t[j]] == colour for i,j in pairwise(order))
               for t in combinations(vertices, max(order)+1))

print("seed MC5, AP6:", census(range(22),(0,1,2,3,4,0),True),
      census(range(22),(0,5,1,4,2,3),False), flush=True)

@cache
def paths(n,start,flip,h):
    w = list(range(start,start+n))[::(-1 if flip else 1)]
    out = {}
    for t in combinations(range(n),h):
        if all(red[w[a]][w[b]] for a,b in pairwise(t)):
            out[t[0],t[-1]] = t
    return out

def matching(a,b,f,g):
    # A vertex of the conflict graph is the cross edge (left i, right j).
    G = nx.Graph()
    G.add_nodes_from(range(182))
    for h in range(1,5):
        for (i,k), p in paths(13,a,f,h).items():
            for (j,l), q in paths(14,b,g,5-h).items():
                G.add_edge(14*k+j,14*i+l, cycle=p+tuple(13+x for x in q))
    M = nx.max_weight_matching(G,maxcardinality=True)
    assert len({v for e in M for v in e}) == 2*len(M)
    wl = list(range(a,a+13))[::(-1 if f else 1)]
    wr = list(range(b,b+14))[::(-1 if g else 1)]
    for u,v in M:
        t = G[u][v]["cycle"]
        assert len(t) == len(set(t)) == 5 and tuple(sorted(t)) == t
        crossing = []
        for x,y in pairwise(t+t[:1]):
            x,y = sorted((x,y))
            if y < 13:
                assert red[wl[x]][wl[y]]
            elif x >= 13:
                assert red[wr[x-13]][wr[y-13]]
            else:
                crossing.append(14*x+y-13)
        assert sorted(crossing) == sorted((u,v))
    return len(M)

results = {}
for a,b in [(0,8)]+[p for p in product(range(10),range(9)) if p!=(0,8)]:
    for f,g in product(range(2),repeat=2):
        results[a,b,f,g] = matching(a,b,f,g)
    if (a,b)==(0,8):
        print("initial four matching sizes:", list(results.values()), flush=True)
hist = Counter(results.values())
live = [t for t,m in results.items() if m<63]
print("matching histogram:", sorted(hist.items()))
print("joins:", len(results), "rejected:",len(results)-len(live),"survive:",len(live))
print("first surviving (left start,right start,left flip,right flip), zero-based:", live[:15])
```
