```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import factorial, prod
import networkx as nx

P = nx.Graph()
for i in range(7):
    P.add_edges_from([(i, (i+1)%7), (i, 7+i), (7+i, 7+(i+2)%7)])
P.remove_node(9)
P.remove_edge(0, 1)
labels = sorted(P)
H = nx.relabel_nodes(P, {v:i for i,v in enumerate(labels)})
n = len(H)
F = (1 << n) - 1
def mask(xs):
    return sum(1 << x for x in xs)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

N = [mask(H[i]) for i in range(n)]
C = [N[i] | 1 << i for i in range(n)]
alpha = [0]*(F+1)
for m in range(1,F+1):
    b = m & -m
    alpha[m] = max(alpha[m^b], 1+alpha[m & ~C[b.bit_length()-1]])
assert n == 13 and alpha[F] == 5
assert nx.check_planarity(H)[0] and not any(nx.triangles(H).values())
print("core labels (original a_i=i, b_i=7+i):", labels)
print("core edges:", sorted(tuple(sorted(e)) for e in H.edges()))
print("independent sets by size:", sorted(Counter(
    m.bit_count() for m in range(F+1) if alpha[m] == m.bit_count()).items()))

@cache
def old_weight(m, marks):
    if not marks:
        return 3*alpha[m]
    b = marks & -marks
    if not m & b:
        return old_weight(m, marks^b)
    return max(old_weight(m^b, marks^b),
               4+old_weight(m & ~C[b.bit_length()-1], marks^b))

ports = [i for i in H if H.degree(i) < 3]
attachments = []
for r in range(4):
    for S in combinations(ports,r):
        s = mask(S)
        if alpha[s] != r:
            continue
        G = H.copy()
        G.add_node(n)
        G.add_edges_from((n,i) for i in S)
        if nx.check_planarity(G)[0]:
            attachments.append(s)
print("individually legal new-vertex neighborhoods:", [tuple(bits(s)) for s in attachments])

for k in range(1,5):
    pairs = list(combinations(range(k),2))
    patterns = []
    for e in range(1 << len(pairs)):
        edges = [pairs[i] for i in bits(e)]
        D = [0]*k
        for x,y in edges:
            D[x] |= 1 << y
            D[y] |= 1 << x
        if any(D[x] & D[y] for x,y in edges):
            continue
        independent = [j for j in range(1 << k)
                       if all(not (D[x] & j) for x in bits(j))]
        patterns.append((edges,D,independent))
    oldmarks = [(O,mask(O)) for O in combinations(range(n),4-k)]
    pair_hist, weight_hist = Counter(), Counter()
    best = None
    graph_count = 0
    for A in combinations_with_replacement(attachments,k):
        if any(sum((s >> i) & 1 for s in A) > 3-H.degree(i) for i in ports):
            continue
        multiplicity = factorial(k)//prod(factorial(c) for c in Counter(A).values())
        G0 = H.copy()
        G0.add_nodes_from(range(n,n+k))
        G0.add_edges_from((n+j,i) for j,s in enumerate(A) for i in bits(s))
        if not nx.check_planarity(G0)[0]:
            continue
        avail = [F]*(1 << k)
        for j in range(1,1 << k):
            b = j & -j
            avail[j] = avail[j^b] & ~A[b.bit_length()-1]
        closed_on_core = C + list(A)
        for edges,D,independent in patterns:
            if any(A[j].bit_count()+D[j].bit_count() > 3 for j in range(k)):
                continue
            if any(A[x] & A[y] for x,y in edges):
                continue
            G = G0.copy()
            G.add_edges_from((n+x,n+y) for x,y in edges)
            if edges and not nx.check_planarity(G)[0]:
                continue
            graph_count += multiplicity
            for O,om in oldmarks:
                T = O + tuple(range(n,n+k))
                pv = tuple(None if G.has_edge(x,y) else
                           int(x<n)+int(y<n)+alpha[F & ~(closed_on_core[x] | closed_on_core[y])]
                           for x,y in combinations(T,2))
                compatible = pv.count(5)
                exact = max(j.bit_count()+old_weight(avail[j],om) for j in independent)
                assert (compatible == 0) == (exact <= 16)
                pair_hist[compatible] += multiplicity
                weight_hist[exact] += multiplicity
                if best is None or (compatible,exact) < best[:2]:
                    best = (compatible,exact,[tuple(bits(s)) for s in A],edges,T,pv)
                    if exact <= 16:
                        print("CANDIDATE:", best, "all edges:", sorted(G.edges()), flush=True)
    assert sum(pair_hist.values()) == graph_count*len(oldmarks) == sum(weight_hist.values())
    print("k =", k, "labeled legal extensions =", graph_count,
          "histogram(number of pairs permitting five core vertices) =", sorted(pair_hist.items()),
          "histogram(exact weighted maximum) =", sorted(weight_hist.items()),
          "closest (compatible pairs, weighted maximum, neighborhoods, new edges local to 0..k-1, T, pair values) =",
          best, flush=True)
```
