```python
from functools import cache
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

# Independently enumerate the octagon's maximal orbit cliques. Extract a
# short description of a maximizer and look for a flat upper certificate.
n = 8
chords = [(i,j) for i in range(n) for j in range(i+2,n) if (i,j) != (0,n-1)]
bit = {e: 1 << k for k,e in enumerate(chords)}
rotbit = [bit[tuple(sorted(((i+4)%8,(j+4)%8)))] for i,j in chords]

def rot(t):
    return sum(b for k,b in enumerate(rotbit) if t >> k & 1)

@cache
def tri(i,j):
    if j-i <= 1:
        return (0,)
    return tuple(a | b | bit.get((i,k),0) | bit.get((k,j),0)
                 for k in range(i+1,j) for a in tri(i,k) for b in tri(k,j))

T = sorted(set(tri(0,7)))
assert len(T) == 132 and all(t.bit_count() == 5 for t in T)
index = {t:i for i,t in enumerate(T)}
orbits = [sorted({t,rot(t)}) for t in T if t <= rot(t) and t & rot(t)]
G = nx.Graph()
G.add_nodes_from(range(len(orbits)))
G.add_edges_from((i,j) for i,j in combinations(G,2)
                 if all(a & b for a in orbits[i] for b in orbits[j]))
w = [len(o) for o in orbits]
hist = Counter()
best, opts = 0, []
for q in nx.find_cliques(G):
    size = sum(w[i] for i in q)
    hist[size] += 1
    if size > best:
        best, opts = size, []
    if size == best:
        opts.append(frozenset(q))
print("octagon maximal orbit cliques by expanded weight:", sorted(hist.items()))
print("maximum, number of maximizers:", best, len(opts))
assert best == 28

# star[g] indexes all full triangulations containing every chord in mask g.
star = {}
for i,t in enumerate(T):
    g = t
    while g:
        star[g] = star.get(g,0) | (1 << i)
        g = (g-1) & t

def genscore(gens):
    return (len(gens), sum(g.bit_count() for g in gens), tuple(sorted(gens)))

shortest = None
for q in opts:
    F = sum(1 << index[t] for i in q for t in orbits[i])
    choices = [(g, S | star[rot(g)]) for g,S in star.items()
               if g <= rot(g) and not (S | star[rot(g)]) & ~F]
    uncovered, gens = F, []
    while uncovered:
        g,S = max(choices, key=lambda x: ((x[1] & uncovered).bit_count(),
                                          -x[0].bit_count(), -x[0]))
        assert S & uncovered
        uncovered &= ~S
        gens.append(g)
    if shortest is None or genscore(gens) < genscore(shortest):
        shortest = gens

family = [t for t in T if any((t & h) == h for g in shortest for h in (g,rot(g)))]
assert len(family) == best and all(a & b for a,b in combinations(family,2))
print("verified maximizer: contain one listed chord set or its half-turn:",
      [[e for e in chords if bit[e] & g] for g in shortest], flush=True)

# A multiset of 28 independent classes covering orbit i at least w[i]
# times would prove the upper bound by simple summation.
classes = [sorted(s) for s in nx.find_cliques(nx.complement(G))
           if all(q.intersection(s) for q in opts)]
print("eligible maximal independent classes:", len(classes), flush=True)
if classes:
    A = csc_matrix([[int(i in s) for s in classes] for i in G])
    res = milp(np.ones(len(classes)), integrality=np.ones(len(classes)),
               bounds=Bounds(0,2),
               constraints=LinearConstraint(A,w,np.inf),
               options={"time_limit":45})
    if res.x is not None:
        cover = [s for s,x in zip(classes,res.x) for _ in range(round(x))]
        assert all(sum(i in s for s in cover) >= w[i] for i in G)
        assert all(not G.has_edge(i,j) for s in cover for i,j in combinations(s,2))
        print("verified independent-cover bound:", len(cover))
        if len(cover) == best:
            print("class masks (bit i = ith surviving orbit by increasing minimum mask):",
                  " ".join(f"{sum(1<<i for i in s):x}" for s in cover))
    else:
        print("no flat certificate returned; maximal clique enumeration is exact")
```
