```python
from functools import lru_cache
from itertools import combinations
from math import comb
import networkx as nx
import sys
sys.setrecursionlimit(5000)

# Test a structural certificate for the same bundles: after removing four
# common simplex vertices, is each staircase step a suspension followed
# solely by stellar subdivisions of edges?
def staircase_link(E, F, p, q):
    Q = {(0,0,0), (1,0,0), (0,1,0), (0,0,1)}
    G = nx.Graph()  # link of the common simplex, initially the (-1)-sphere
    steps = [(-1,(0,1)), (-1,(0,2)), (-1,(1,2))] + [(1,E)]*p + [(-1,F)]*q
    sizes = []
    for sign, (i,j) in steps:
        old = Q | set(G)
        h = {x: (x[i]+x[j] if sign == 1 else 1-x[i]-x[j]) for x in old}
        assert set(h.values()) == {0,1} and sum(h[x] for x in Q) == 2
        u,v = sorted(x for x in Q if h[x])
        active = sorted(x for x in G if h[x])
        rank = {x:r for r,x in enumerate([u]+active+[v])}
        Qnew = {x+(int(x == v),) for x in Q}
        top = {x:x+(h[x],) for x in G}
        R = nx.relabel_nodes(G, top)
        U, V = u+(1,), v+(0,)
        R.add_nodes_from([U,V])
        R.add_edges_from((pole,y) for pole in (U,V) for y in top.values())
        for x in active:
            y,w = top[x], x+(0,)
            assert R.has_edge(V,y) and w not in R
            common = set(R[V]) & set(R[y])
            R.remove_edge(V,y)
            R.add_edges_from((w,z) for z in common | {V,y})

        # Independently generate the common-order staircase adjacency.
        # Over an old simplex, the bottom prefix and top suffix share a pivot.
        lifts = sorted(x+(z,) for x in old for z in range(h[x]+1))
        assert set(lifts) == Qnew | set(R) and Qnew.isdisjoint(R)
        for a,b in combinations(lifts,2):
            x,y = a[:-1],b[:-1]
            adjacent = x == y or x in Q or y in Q or G.has_edge(x,y)
            if x != y and h[x] and h[y] and a[-1] != b[-1]:
                bot,up = (x,y) if a[-1] == 0 else (y,x)
                adjacent &= rank[bot] < rank[up]
            assert adjacent == (a in Qnew or b in Qnew or R.has_edge(a,b))
        Q,G = Qnew,R
        assert tuple(map(sum,zip(*Q))) == (1,)*len(u+(0,))
        sizes.append((len(active),len(G)))
    return G,sizes

def face_numbers(G):
    vertices = sorted(G, key=G.degree.__getitem__)
    ids = {x:i for i,x in enumerate(vertices)}
    nb = [sum(1<<ids[y] for y in G[x]) for x in vertices]
    @lru_cache(None)
    def clique_poly(mask):
        if not mask:
            return (1,)
        bit = mask & -mask
        a = list(clique_poly(mask ^ bit))
        b = clique_poly(mask & nb[bit.bit_length()-1])
        a += [0]*max(0,len(b)+1-len(a))
        for j,c in enumerate(b):
            a[j+1] += c
        return tuple(a)
    out = clique_poly((1<<len(G))-1)
    clique_poly.cache_clear()
    return out

G, sizes = staircase_link((0,3),(2,4),1,5)
f = face_numbers(G)
s = len(f)-1
h = tuple(sum((-1)**(i-j)*comb(s-j,i-j)*f[j] for j in range(i+1))
          for i in range(s+1))
g = []
for i in range(s//2+1):
    g.append(h[i]-sum(comb(s-2*j,i-j)*c for j,c in enumerate(g)))
assert s == 9 and h == (1,349,10505,79571,207414,207414,79571,10505,349,1)
print("seed steps (# edge subdivisions, resulting link vertices):",sizes)
print("seed link face counts including empty face:",f)
print("h from the flag link:",h,"gamma:",g)
```
