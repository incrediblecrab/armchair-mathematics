```python
from collections import Counter
import networkx as nx

def rooted_code(G, v, parent=None):
    return "(" + "".join(sorted(rooted_code(G, w, v) for w in G[v] if w != parent)) + ")"

# Independently verify a short left certificate using p_j = u for every j.
# For an edge subset A of a k-vertex forest the term is (-1)^|A| u^(k-|A|).
seen, pairs = set(), Counter()
for G in nx.nonisomorphic_trees(8):
    for root in G:
        code = rooted_code(G, root)
        if code in seen:
            continue
        seen.add(code)
        children = dict(nx.bfs_successors(G, root))
        leaves = sum(not children.get(v) for v in G)
        twigs = sum(len(ch) == 1 and not children.get(ch[0]) for ch in children.values())
        f, df = [0]*9, [0]*9
        for mask in range(256):
            W = [v for v in G if mask >> v & 1]
            if W and (root not in W or not nx.is_connected(G.subgraph(W))):
                continue
            k = 8-len(W)
            e = sum(not ((mask >> a | mask >> b) & 1) for a,b in G.edges)
            for A in range(1 << e):
                r = A.bit_count()
                sign = (-1)**r
                f[k] += sign
                df[k] += sign*(k-r)
        assert f[0] == 1
        g = []  # coefficients of (partial_u log F_U)|_{u=1} = df/f
        for k in range(8):
            g.append(df[k]-sum(f[i]*g[k-i] for i in range(1,k+1)))
        assert [g[0]] + [g[i]+g[i-1] for i in range(1,8)] == [0,leaves,twigs,0,0,0,0,0]
        pairs[g[6],g[7]] += 1

assert len(seen) == 115
print("([t^6]g,[t^7]g) : number of rooted order-8 types", sorted(pairs.items()))
print("certificate [t^7](1+t) partial_u log F_U at u=1:", sum(v for (a,b),v in pairs.items() if a+b==0), "zeros")
print("same functional on t^7 K: derivative of u^3-u^5 at 1 =", 3-5)
```
