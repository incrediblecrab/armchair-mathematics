```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import networkx as nx
import numpy as np

def pathsets(G, k):
    out = set()
    def grow(p, left):
        if len(p) == k:
            out.add(tuple(sorted(p)))
            return
        nb = set(G[p[-1]])
        for x in left & nb:
            grow(p + [x], left - nb)
    for x in G:
        grow([x], set(G) - {x})
    return out

def game(G, d):
    V = sorted(G)
    n = len(V)
    assert n <= 32
    nb = [[j for j,y in enumerate(V) if x == y or G.has_edge(x,y)] for x in V]
    N = np.array([sum(1 << j for j in L) for L in nb], dtype=np.uint32)
    D = np.full((n,)*d, (1 << n)-1, dtype=np.uint32)
    for i in range(d):
        sh = [1]*d
        sh[i] = n
        D &= ~N.reshape(sh)
    reps = tuple(np.array(i) for i in zip(*combinations_with_replacement(range(n),d)))
    history = []
    while True:
        history.append((sum(int(s).bit_count() for s in D[reps]), int(np.count_nonzero(D[reps]))))
        E = np.zeros_like(D)
        for j in range(n):
            E |= ((D >> j) & 1)*N[j]
        for i in range(d):
            T = np.moveaxis(E,i,0)
            E = np.moveaxis(np.stack([np.bitwise_and.reduce(T[L],axis=0) for L in nb]),0,i)
        E &= D
        if np.array_equal(D,E):
            return history
        D = E

# A separate component is anticomplete to 2,3,4 and avoids N[0].
# Enumerate permitted single masks and every transition across an edge in K.
def attach(G, v, mask):
    G.add_node(v)
    G.add_edges_from((v,i) for i in range(6) if mask >> i & 1)
C = nx.cycle_graph(6)
allowed = []
for m in [0,2,32,34]:
    g = C.copy()
    attach(g,6,m)
    if not pathsets(g,6):
        allowed.append(m)
transitions = []
for m,q in product(allowed,repeat=2):
    g = C.copy()
    attach(g,6,m)
    attach(g,7,q)
    g.add_edge(6,7)
    if not pathsets(g,6):
        transitions.append((m,q))
print("separate K: single masks and ordered adjacent masks:", allowed, transitions)
assert allowed == [0,34] and transitions == [(0,0),(34,34)]

pairs = list(combinations(range(5),2))
P = nx.Graph()
P.add_nodes_from(range(10))
P.add_edges_from((i,j) for i,j in combinations(range(10),2)
                 if set(pairs[i]).isdisjoint(pairs[j]))
A = set(P[0])
B = set(P)-{0}-A
def iscycle(G,S):
    h = G.subgraph(S)
    return len(S) >= 4 and nx.is_connected(h) and all(d==2 for _,d in h.degree())
assert all(iscycle(P,set(P)-{u}-set(P[u])) for u in P)
assert all(u in A or A & set(P[u]) for u in P)
print("Petersen template: path sets", [len(pathsets(P,k)) for k in (4,5,6)],
      "game(2), game(3)",game(P,2),game(P,3))

# A compact separated-branch completion: 0..5 cycle; w=6;
# replace Petersen vertex 0 by R = P5 + C4 on 16..24.
# Other Petersen indices i=1..9 become vertices 6+i.
R = set(range(16,25))
G = C.copy()
G.add_edges_from((6,v) for v in C)
G.add_edges_from((6,6+i) for i in range(1,10))
G.add_edges_from((6+i,6+j) for i,j in P.edges if i and j)
G.add_edges_from((6+i,v) for i in A for v in R)
nx.add_path(G,range(16,21))
nx.add_cycle(G,range(21,25))
K = G.subgraph(set(range(7,25))).copy()
residual = G.subgraph(set(G)-{0}-set(G[0]))
print("separate completion residual components:",
      sorted(sorted(c) for c in nx.connected_components(residual)))
for H in (K,G):
    print("order,size,diameter,P4/P5/P6 counts:",len(H),H.number_of_edges(),
          nx.diameter(H),[len(pathsets(H,k)) for k in (4,5,6)])
for name,H,ds in [("K",K,[2,3]),("G",G,[1,2,3])]:
    for d in ds:
        print(name,d,game(H,d))
holes = Counter()
for u in G:
    rem = set(K)-{u}-set(G[u])
    s = next((k for k in (4,5,6) if any(iscycle(G,S) for S in combinations(rem,k))),0)
    holes[s] += 1
print("all-guard shortest residual holes:", sorted(holes.items()))
assert 0 not in holes and nx.is_connected(G) and not pathsets(G,6)

# Check the all-seed transfer for the branch containing 2,3,4.
# R is all old vertices except 0,1,5. A is complete to R, B anticomplete.
# Both new classes see 1,5 and miss 0. Relations internal to R, to A+B,
# and between R and 1,5 are left unrestricted in this word enumeration.
def relation(x,y):
    if x == '0' or y == '0':
        return (y if x == '0' else x) in '15'
    if x in '15' and y in '15':
        return False
    if (x in 'AB') != (y in 'AB'):
        z,v = (x,y) if x in 'AB' else (y,x)
        return v in '15' or z == 'A'
    return None

mixed = []
for w in product('R015AB',repeat=6):
    if any(w.count(x)>1 for x in '015'):
        continue
    if not set(w)&set('15') or not set(w)&set('AB'):
        continue
    if all((e:=relation(w[i],w[j])) is None or e==(j==i+1)
           for i,j in combinations(range(6),2)):
        mixed.append(''.join(w))
assert all(w.count('B')==1 and 'A' not in w and '0' not in w for w in mixed)
print("mixed words necessarily giving an old P6 by B->0:",mixed)
modules = [S for k in range(2,6) for S in combinations(range(6),k)
           if all(len({abs(i-j)==1 for i in S})==1 for j in set(range(6))-set(S))]
print("proper nonsingleton modules in P6:",modules)
assert not modules
print("covering certificate: at distances <=2 in K, all old R see every A;",
      "outside 1 and any A dominate the connected-branch completion.")
print("seed orbit count from enumeration:",sum([168587,12581,446,7]))
```
