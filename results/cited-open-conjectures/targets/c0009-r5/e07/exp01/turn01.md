```python
from itertools import combinations as C, product
from collections import Counter, defaultdict
import networkx as nx

W = nx.Graph()
W.add_nodes_from(range(27))
def row(vertices, neighbors):
    W.add_edges_from(product(vertices, neighbors))
row([0,2], range(12,27))
row([1], [*range(7,20),24,26])
row([3,5,6], [*range(7,20),22,24,26])
row([4], [*range(12,25),26])
row([7], range(15,27))
row([8], [15,16,*range(18,27)])
row([9], [17,*range(19,27)])
row([10], range(18,27))
row([11], [15,*range(18,27)])
row(range(12,15), range(20,27))
row(range(15,20), [20,21,23,25])
assert len(W.edges) == 199
triples = list(product(range(7,12), [1,3,5,6,20,21,23,25], range(15,20)))
assert len(triples) == 200

# Collapse vertices with identical open blue neighborhoods before testing
# isomorphism; the multiplicities are vertex colors of the quotient.
def quotient(G):
    twins = defaultdict(list)
    for v in G:
        twins[frozenset(G[v])].append(v)
    Q = nx.Graph()
    classes = list(twins.values())
    for i, vs in enumerate(classes):
        Q.add_node(i, weight=len(vs))
        for j in range(i):
            if G.has_edge(vs[0], classes[j][0]):
                Q.add_edge(i,j)
    return Q

buckets = defaultdict(list)
groups = []
for t in triples:
    Q = quotient(W.subgraph(set(W)-set(t)))
    key = tuple(sorted((Q.nodes[i]['weight'], Q.degree(i),
                        tuple(sorted(Q.nodes[j]['weight'] for j in Q[i]))) for i in Q))
    for oldQ, group in buckets[key]:
        if nx.is_isomorphic(Q, oldQ, node_match=lambda x,y: x['weight']==y['weight']):
            group.append(t)
            break
    else:
        group = [t]
        groups.append(group)
        buckets[key].append((Q,group))

# Enumerate the sparse eight-sets once on W, pruning only when two
# blue edges already exist. Record their original vertex masks.
adj = [sum(1<<j for j in W[i]) for i in W]
sparse = [[],[]]
def sparse_dfs(start, k, mask, nblue):
    if k == 8:
        sparse[nblue].append(mask)
        return
    for v in range(start, 27-(8-k)+1):
        m = nblue + (mask & adj[v]).bit_count()
        if m <= 1:
            sparse_dfs(v+1,k+1, mask|(1<<v), m)
sparse_dfs(0,0,0,0)

stats = Counter()
for group in groups:
    D = sum(1<<v for v in group[0])
    stats[tuple(sum(not (s&D) for s in pool) for pool in sparse)] += 1
print("isomorphism classes:", len(groups), "multiplicity histogram:", sorted(Counter(map(len,groups)).items()))
print("W eight-sets with 0,1 blue edges:", list(map(len,sparse)))
print("(red cliques, sole-blue supports):number of classes", sorted(stats.items()))
print("representatives (B, L-or-H, D):", [g[0] for g in groups])
```
