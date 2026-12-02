```python
from functools import cache
from itertools import combinations
import networkx as nx

def root_code(G, v, parent=None):
    return tuple(sorted(root_code(G, w, v) for w in G[v] if w != parent))

free = list(nx.nonisomorphic_trees(7))
branches = sorted({root_code(G, v) for G in free for v in G})
assert (len(free), len(branches)) == (11, 48)

p, q = 2**61 - 1, 2
inv = [0] + [pow(1 - q**j, -1, p) for j in range(1, 31)]

@cache
def rooted(T):
    # B(q^c) counts colorings with root color c. A child U contributes
    # S_U - B_U(q^c), excluding exactly its incompatible root color.
    B = [0, 1]
    for U in T:
        S, child = rooted(U)
        factor = [S] + [-b for b in child[1:]]
        prod = [0] * (len(B) + len(factor) - 1)
        for i, a in enumerate(B):
            for j, b in enumerate(factor):
                prod[i+j] += a*b
        B = [a % p for a in prod]
    # Summing (q^c)^j over c >= 0 gives the rational function 1/(1-q^j).
    S = sum(B[j]*inv[j] for j in range(1, len(B))) % p
    return S, tuple(B)

for G in free:
    assert len({rooted(root_code(G, v))[0] for v in G}) == 1

ids = range(len(branches))
K = {(a,b): rooted((branches[a], branches[b]))[0]
     for a,b in combinations(ids, 2)}

sets = comparisons = 0
ties = []
certificate = 1
for a,b,c,d in combinations(ids, 4):
    products = (K[a,b]*K[c,d] % p, K[a,c]*K[b,d] % p, K[a,d]*K[b,c] % p)
    sets += 1
    for i,j in combinations(range(3), 2):
        comparisons += 1
        delta = (products[i] - products[j]) % p
        certificate = certificate * delta % p
        if delta == 0:
            ties.append(((a,b,c,d), i, j))

assert (len(K), sets, comparisons) == (1128, 194580, 583740)
print("p, q:", p, q)
print("halves, distinct half residues:", len(K), len(set(K.values())))
print("four-sets, comparisons, modular ties:", sets, comparisons, len(ties))
print("product of all signed differences modulo p:", certificate)
for ids4, i, j in ties[:5]:
    print("tied pairings:", i, j, "branch codes:", [branches[k] for k in ids4])
```
