```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
import networkx as nx
import numpy as np

# Greenwood-Gleason coloring: the three connection sets are multiplicative
# cosets of the order-five subgroup of GF(16)^*, with addition = bitwise XOR.
def xtime(x):
    return ((x << 1) ^ (0b10011 if x & 8 else 0)) & 15

powers = [1]
for _ in range(14):
    powers.append(xtime(powers[-1]))
assert len(set(powers)) == 15 and xtime(powers[-1]) == 1
cosets = [set(powers[j::3]) for j in range(3)]
assert all(not any(x ^ y in S for x in S for y in S) for S in cosets)
def graph(S):
    G = nx.Graph()
    G.add_nodes_from(range(16))
    G.add_edges_from((x, x ^ s) for x in range(16) for s in S)
    return G
families = [[tuple(sorted(I)) for I in nx.find_cliques(nx.complement(graph(S)))]
            for S in cosets[:2]]
print("maximal independent sets, each factor:", [Counter(map(len, F)) for F in families])
assert max(map(len, families[0])) == 5

# For a uniformly random perfect matching, X_k counts k-point independent
# rectangles that are fully matched. E[X_k^2] uses orbits of ordered pairs
# of k-subsets, determined exactly by their intersection size.
for k in (3, 4, 5):
    F = {sum(1 << x for x in A) for I in families[0] for A in combinations(I, k)}
    pairs = Counter((s & t).bit_count() for s in F for t in F)
    mean = Fraction(len(F)**2, comb(16, k))
    second = sum(Fraction(c*c, comb(16,k)*comb(k,h)*comb(16-k,k-h))
                 for h,c in pairs.items())
    print("b=1 k", k, "#sets", len(F), "mean", mean,
          "P(max>=k) in", (mean**2 / second, min(Fraction(1), mean)))

# Enumerate every Cayley incidence host e=(x,x^t), t in T. The coset-1
# factor is an isomorphic relabeling of coset 0. For all simple regular
# hosts, two translated neighborhoods give the lower bound ceil(25b/16).
rows = np.unique(np.array([
    [sum((x ^ t) in J for x in I) for t in range(16)]
    for I in families[0] for J in families[1]], dtype=np.int16), axis=0)
print("distinct translate-load vectors", len(rows))
for b in range(1,17):
    # Translation invariance permits fixing 0 in T, even for b=16.
    best, witness = 26, None
    Ts = [(0,) + rest for rest in combinations(range(1,16), b-1)]
    for j in range(0,len(Ts),256):
        block = Ts[j:j+256]
        indicators = np.zeros((len(block),16), dtype=np.int16)
        indicators[np.arange(len(block))[:,None], np.array(block)] = 1
        scores = (indicators @ rows.T).max(axis=1)
        ix = int(scores.argmin())
        if int(scores[ix]) < best:
            best, witness = int(scores[ix]), block[ix]
    lower = (25*b+15)//16
    assert lower <= best
    print("b", b, "all-host lower", lower, "Cayley min", best, "T", witness)
```
