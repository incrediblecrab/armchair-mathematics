```python
from collections import Counter
from itertools import combinations
import networkx as nx

# Independent check of the minimal rejections, without SAT.
cores = ['C~', 'FFqbG', 'IJ?kcUCQG', 'IIOkcUCKG', 'IF`?W]_WG',
         'MBOGcUCGK?GBH??a_', 'OF???]_WG?G`_AAA`O?K@']

def unrestricted_prefixes(G):
    # Process cubic centres in numerical order. Each triple has three
    # choices of equal pair. Contract that pair, retaining all inequalities.
    triples = [tuple(sorted(G[v])) for v in sorted(G) if G.degree(v)==3]
    counts = [0]*(len(triples)+1)
    def edge(a,b):
        return (a,b) if a<b else (b,a)
    def visit(i,rep,neq):
        counts[i] += 1
        if i==len(triples): return
        a,b,c = (rep[v] for v in triples[i])
        for x,y,z in [(a,b,c),(b,c,a),(c,a,b)]:
            if x==z or y==z or edge(x,y) in neq: continue
            if x==y:
                visit(i+1,rep,neq | {edge(x,z)})
            else:
                r = tuple(x if u==y else u for u in rep)
                d = {edge(x if u==y else u,x if v==y else v) for u,v in neq}
                visit(i+1,r,d | {edge(x,z)})
    visit(0,tuple(range(len(G))),{edge(a,b) for a,b in G.edges})
    return counts

def four_partitions(G):
    # Count actual valid partitions into <=4 colour classes, once each.
    T = [set(G[v]) for v in G if G.degree(v)==3]
    used = set()
    order = []
    while len(used)<len(G):
        def score(v):
            return (sum(t-used=={v} for t in T),len(set(G[v])&used),
                    sum(len(t&used) for t in T if v in t),-v)
        v = max(set(G)-used,key=score)
        used.add(v)
        order.append(v)
    back = [[u for u in G[v] if order.index(u)<i] for i,v in enumerate(order)]
    check = [[tuple(t) for t in T if v in t and t<=set(order[:i+1])]
             for i,v in enumerate(order)]
    c = [-1]*len(G)
    def visit(i,num):
        if i==len(G): return 1
        v = order[i]
        total = 0
        for h in range(min(4,num+1)):
            if any(c[u]==h for u in back[i]): continue
            c[v] = h
            if all(len({c[a],c[b],c[d]})==2 for a,b,d in check[i]):
                total += visit(i+1,max(num,h+1))
        c[v] = -1
        return total
    return visit(0,0)

GP = nx.Graph()
for i in range(7):
    GP.add_edges_from([(i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7)])
assert nx.is_isomorphic(GP,nx.from_graph6_bytes(cores[5].encode()))

for name in cores:
    G = nx.from_graph6_bytes(name.encode())
    counts = unrestricted_prefixes(G)
    assert counts[-1]==0
    children = Counter()
    for a,b in list(G.edges):
        G.remove_edge(a,b)
        children[four_partitions(G)] += 1
        G.add_edge(a,b)
    assert 0 not in children
    print(repr(name), "surviving equal-pair prefixes", counts,
          "one-edge deletion partition count : multiplicity", sorted(children.items()),
          flush=True)

K = nx.from_graph6_bytes(b'FFqbG')
print("seven-vertex obstruction edges",sorted(tuple(sorted(e)) for e in K.edges))
for a,b in [(0,1),(0,7),(7,9)]:
    J = GP.copy()
    J.remove_edge(a,b)
    print("GP deleted",(a,b),"valid four-palette partitions",four_partitions(J))
```
