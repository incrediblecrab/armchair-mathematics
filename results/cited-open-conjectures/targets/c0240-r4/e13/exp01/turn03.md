```python
from collections import Counter
from functools import reduce
from itertools import combinations_with_replacement
from operator import and_
import networkx as nx

def audit(A, C, k):
    n = 11*k
    full = (1 << n) - 1
    D = sum(1 << x for x in range(n)
            if x % 11 in A or (x % 11 in C and x % k == 0))

    def rot(p, t):
        return ((p << t) | (p >> (n-t))) & full

    blocks = [rot(D,t) for t in range(n)]
    W = {}
    for t,d in enumerate(blocks):
        x = d
        while True:
            W[x] = W.get(x,0) | (1 << t)
            if not x:
                break
            x = (x-1) & d
    weights = Counter(W.values())
    target = 1 << D.bit_count()
    assert len(set(blocks)) == n
    assert all(sum(w for p,w in weights.items() if p & (1 << t)) == target
               for t in range(n))

    # A family with no common witness has no singleton witness mask.
    V = [p for p in weights if p.bit_count() >= 2]
    graph = nx.Graph()
    graph.add_nodes_from((p, {"weight":weights[p]}) for p in V)
    graph.add_edges_from((p,q) for i,p in enumerate(V) for q in V[:i] if p&q)
    neighbors = {p:set(graph[p]) for p in V}
    reps = {min(rot(p,t) for t in range(n)) for p in V}
    pools = []
    peaks = Counter()
    for p in reps:
        m = p.bit_count()
        cand = {q for q in neighbors[p] if q.bit_count() >= m}
        bound = weights[p] + sum(weights[q] for q in cand)
        peaks[m] = max(peaks[m], bound)
        pools.append((bound,p,cand))

    best, winning = 0, []
    def search(chosen, base, common, cand):
        nonlocal best, winning
        if base + sum(weights[q] for q in cand) <= best:
            return
        more, w = nx.max_weight_clique(graph.subgraph(cand), weight="weight")
        if base + w <= best:
            return
        leftover = reduce(and_, more, common)
        if not leftover:
            best, winning = base+w, chosen+list(more)
            return
        # The relaxed optimum is principal. Every nonprincipal solution must
        # choose some mask omitting this bit; branch on the first such mask.
        bit = leftover & -leftover
        rest = set(cand)
        for q in sorted((q for q in cand if not q & bit),
                        key=lambda q:(-weights[q],q)):
            rest.remove(q)
            search(chosen+[q], base+weights[q], common&q, rest & neighbors[q])

    for bound,p,cand in sorted(pools, key=lambda e:(-e[0], e[1])):
        if bound <= best:
            break
        search([p], weights[p], p, cand)

    masks = set(winning)
    holes = {x for x,p in W.items() if p in masks}
    assert len(holes) == best and reduce(and_, masks, full) == 0
    bits = [1 << i for i in range(n)]
    assert all(x^b in holes for x in holes for b in bits if x&b)
    maxima = sorted(x for x in holes if not any(x|b in holes for b in bits if not x&b))
    assert all(any(((x|y) & ~d) == 0 for d in blocks)
               for x,y in combinations_with_replacement(maxima,2))
    print("k,A =",k,A,"D =", [i for i in range(n) if D >> i & 1],
          "eligible holes/masks =",len(W),len(weights),
          "anchor pool peaks m=2,m>=3 =",peaks[2],max(v for m,v in peaks.items() if m>=3),
          "best nonprincipal/principal =",best,target,
          "nonprincipal maximal holes (bit i = cyclic residue i) =",
          [hex(x) for x in maxima], flush=True)

for k in (2,1):
    for A,C in [((0,1,3),(2,4,6)), ((0,1,2),(4,5,6))]:
        audit(A,C,k)
```
