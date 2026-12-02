```python
from itertools import combinations
from functools import cache
from collections import Counter
from math import isqrt
import networkx as nx
import sympy as sp

# Audit every compatible support directly, without maximal-support pruning
# or assuming that a subgraph inherits its parent's clique number.
@cache
def h(a, b):
    return sum(1 if (i-j) % 5 in (0, 1, 4) else -1
               for i in range(5) if a >> i & 1
               for j in range(5) if b >> j & 1)

@cache
def prod(a, b):
    t = h(abs(a), abs(a)) * h(abs(b), abs(b))
    r = isqrt(t)
    z = h(abs(a), abs(b)) - (r if a*b > 0 else -r)
    return z//2 if r*r == t and z in (0, 2) else None

types = [a for a in range(-31, 32) if a and h(abs(a), abs(a)) > 0]
K = nx.Graph()
K.add_nodes_from(types)
K.add_edges_from((a, b) for a, b in combinations(types, 2) if prod(a, b) is not None)
actions = [{a: flip * (1 if a > 0 else -1) *
            sum(1 << ((shift + direction*i) % 5)
                for i in range(5) if abs(a) >> i & 1) for a in types}
           for flip in (1, -1) for shift in range(5) for direction in (1, -1)]

def graph(S):
    G = nx.cycle_graph(5)
    for i, a in enumerate(S, 5):
        G.add_edges_from((i, j) for j in range(5) if abs(a) >> j & 1)
    G.add_edges_from((i, j) for (i, a), (j, b) in combinations(enumerate(S, 5), 2)
                     if prod(a, b) == 1)
    return G

@cache
def assignment_bits(n):
    # Bit j encodes the partition with first part given by the bits of j.
    allbits = (1 << (1 << n)) - 1
    masks = []
    for i in range(n):
        q = 1 << i
        masks.append((allbits // ((1 << (2*q)) - 1)) * (((1 << q) - 1) << q))
    return allbits, masks

def partition(G, k):
    G = nx.convert_node_labels_to_integers(G)
    live, b = assignment_bits(len(G))
    for i, j in G.edges():
        if k == 3:
            live &= ~(b[i] & b[j])
        for z in G[i].keys() & G[j].keys():
            if z > max(i, j):
                live &= b[i] | b[j] | b[z]
                if k == 4:
                    live &= ~(b[i] & b[j] & b[z])
    return bool(live)

def colorable(G, k):
    color = {}
    def go():
        if len(color) == len(G):
            return True
        options = {v: set(range(k)) - {color[u] for u in G[v] if u in color}
                   for v in G if v not in color}
        v = min(options, key=lambda u: len(options[u]))
        for c in options[v]:
            color[v] = c
            if go():
                return True
            del color[v]
        return False
    return go()

refs = [(-30,-29,-22,-11,1), (-26,-22,-21,-13,-11)]
reference_graphs = [graph(S) for S in refs]
seen = set()
rooted = Counter()
labelled = Counter()
walked = 0
for raw in nx.enumerate_all_cliques(K):
    walked += 1
    S = tuple(sorted(raw))
    if S in seen:
        continue
    orbit = {tuple(sorted(f[a] for a in S)) for f in actions}
    assert not (orbit & seen)
    seen.update(orbit)
    G = graph(S)
    omega = max(map(len, nx.find_cliques(G)))
    assert omega in (2, 3, 4)
    if omega == 2:
        status = "triangle-free"
    elif partition(G, omega):
        status = "partition"
    else:
        matches = [i for i, H in enumerate(reference_graphs) if nx.is_isomorphic(G, H)]
        assert len(matches) == 1
        status = "exception " + str(matches[0]+1)
    rooted[omega, status] += 1
    labelled[omega, status] += len(orbit)
assert walked == len(seen) == sum(labelled.values())
print("all nonempty supports (fixed labelled pentagon, before symmetry):", walked)
for key in sorted(rooted):
    print(key, "labelled", labelled[key], "symmetry orbits", rooted[key])

x = sp.Symbol("x")
for S, G in zip(refs, reference_graphs):
    assert colorable(G, 4)
    for v in G:
        H = G.copy()
        H.remove_node(v)
        assert partition(H, 3)
    A = sp.Matrix(nx.to_numpy_array(G, nodelist=range(10), dtype=int).tolist())
    one = sp.ones(10, 1)
    assert A*one == 5*one
    K0 = sp.Matrix.hstack(*A.nullspace())
    N = K0*(K0.T*K0).inv()*K0.T
    R = (A + N).inv() - N
    assert A*R*A == A and R*one == one/5 and R == R.T
    cap = max(R)
    pcap = (40+25*cap)/108
    assert pcap < sp.Rational(4, 9)
    sextic = sp.Poly(A.charpoly(x).as_expr(), x).exquo(sp.Poly(x**4, x))
    roots = sp.roots(sextic.as_expr(), x)
    assert sum(roots.values()) == 6 and all(t.is_positive is not None for t in roots)
    P = sp.expand(sum(m*t**2 for t, m in roots.items() if t.is_positive))
    print("S", S, "max pseudoinverse entry", cap, "conditional normalized P <=", pcap,
          "unit P =", P, "unit D =", P-sp.Rational(400, 9))
```
