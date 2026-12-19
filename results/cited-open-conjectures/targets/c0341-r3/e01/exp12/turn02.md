```python
from collections import Counter, deque
from itertools import product
import networkx as nx

# One cap has rim r_i, port p_j, and spokes r_i--s_i--p_(2i).
# One block has two such ports and two sets of spokes sharing a single rim.
# Try a rotation-equivariant certificate on seven equiprobable independent sets.
def shift(S, d):
    return frozenset((c+d) % 7 for c in S)

R = [shift({0, 2, 4}, i) for i in range(7)]
S = [shift({3, 5, 6}, i) for i in range(7)]
P = [shift({0, 1, 2}, 4*j) for j in range(14)]

def trace_law(port):
    return Counter(sum(1 << j for j, colors in enumerate(port) if c in colors)
                   for c in range(7))

def cycle_traces(n):
    return [m for m in range(1 << n)
            if not (m & (((m << 1) % (1 << n)) | (m >> (n-1))))]

traces = cycle_traces(14)
law = trace_law(P)
assert set(law) <= set(traces)
assert all(R[i].isdisjoint(R[(i+1) % 7]) and
           S[i].isdisjoint(R[i] | P[2*i]) for i in range(7))
assert all(P[j].isdisjoint(P[(j+1) % 14]) for j in range(14))
assert all(len(colors) == 3 for colors in P+R+S)
print("port law: denominator 7; nonzero mask numerators", sorted(law.items()),
      "empty numerator", law[0], "total independent traces", len(traces))

# Check both full-law equality and a deterministic coupling for each twist.
# A right local port index j is identified with left index e*j+d.
def perm(e, d):
    return tuple((e*c + 4*d + (2 if e == -1 else 0)) % 7 for c in range(7))

for e, d in product((1, -1), range(14)):
    Q = [None]*14
    f = perm(e, d)
    assert len(set(f)) == 7
    for j in range(14):
        k = (e*j+d) % 14
        Q[k] = P[j]
        assert frozenset(f[c] for c in P[j]) == P[k]
    qlaw = trace_law(Q)
    assert all(qlaw[m] == law[m] for m in traces)
print("all 28 dihedral twists preserve all trace probabilities and lift to color permutations")

def chain(twists):
    g, colors = nx.Graph(), {}
    gauge = tuple(range(7))
    def put(v, C, f):
        value = frozenset(f[c] for c in C)
        if v in colors:
            assert colors[v] == value
        colors[v] = value
    for h in range(len(twists)+1):
        for i in range(7):
            v = ('r', h, i)
            put(v, R[i], gauge)
            g.add_edge(v, ('r', h, (i+1) % 7))
        ports = []
        if h > 0:
            ports.append((h-1, *twists[h-1]))
        if h < len(twists):
            ports.append((h, 1, 0))
        for t, e, d in ports:
            def port(j):
                return ('p', t, (e*j+d) % 14)
            for j in range(14):
                put(port(j), P[j], gauge)
                g.add_edge(port(j), port(j+1))
            for i in range(7):
                s = ('s', h, t, i)
                put(s, S[i], gauge)
                g.add_edges_from([(('r', h, i), s), (s, port(2*i))])
        if h < len(twists):
            gauge = tuple(gauge[c] for c in perm(*twists[h]))
    assert set(colors) == set(g)
    assert all(len(C) == 3 for C in colors.values())
    assert all(colors[u].isdisjoint(colors[v]) for u, v in g.edges)
    return g

def odd_girth(g):
    best = float('inf')
    for root in g:
        dist = {(root, 0): 0}
        queue = deque(dist)
        while queue:
            u, p = queue.popleft()
            if (u, p) == (root, 1):
                best = min(best, dist[u, p])
                break
            for v in g[u]:
                state = (v, 1-p)
                if state not in dist:
                    dist[state] = dist[u, p]+1
                    queue.append(state)
    return best

alpha = max(m.bit_count() for m in cycle_traces(7))
print("unit weights on one rim: W=7, A=", alpha, sep="")
for ds in product(range(2), repeat=3):
    # End cap -- block -- block -- end cap: three C14 interfaces.
    g = chain([(1, d) for d in ds])
    print("twist parities", ds, "V,E", len(g), g.number_of_edges(),
          "planar", nx.check_planarity(g)[0], "odd girth", odd_girth(g),
          "verified (7:3); rim lower bound 7/%d" % alpha)
```
