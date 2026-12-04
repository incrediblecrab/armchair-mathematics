```python
from itertools import product, groupby
from math import comb, prod
import networkx as nx
import numpy as np

def K(m, t):
    d = m - (m - t) % 2
    return (1 << (m - d)) * sum(comb(d, j) for j in range((d - t) // 2 + 1))

def spans(values):
    out = []
    for _, group in groupby(enumerate(sorted(values)), lambda pair: pair[1] - pair[0]):
        run = [v for _, v in group]
        out.append((run[0], run[-1]))
    return tuple(out)

def experiment(a):
    n, h = 2*a + 3, a//2
    blocks = (a, 1, 1, 1, a)
    benchmark = {m: K(m, 2)*K(n-m, 2) for m in range(2, n-1)}
    M = max(benchmark.values())
    weights, P, Q = {}, set(), set()
    for s in product(*(range(b + 1) for b in blocks)):
        i, x, y, z, j = s
        weights[s] = prod(comb(b, k) for b, k in zip(blocks, s))
        if i >= h+1 and y+z+j <= h:
            P.add(s)
        if i+x+y >= h+2 and j <= h-1:
            Q.add(s)

    def weight(types):
        return sum(weights[s] for s in types)

    assert sum(weights.values()) == 1 << n
    assert weight(P) == weight(Q) == M
    L, R, common = sorted(Q-P), sorted(P-Q), P & Q
    source, sink = "source", "sink"
    graph = nx.DiGraph()
    inf = weight(P | Q) + 1
    for s in L:
        graph.add_edge(source, s, capacity=weights[s])
    for t in R:
        graph.add_edge(t, sink, capacity=weights[t])
    for s in L:
        for t in R:
            delta = [v+w-b for v, w, b in zip(s, t, blocks)]
            if sum(max(0, d) for d in delta) < 2 or sum(max(0, -d) for d in delta) < 2:
                graph.add_edge(s, t, capacity=inf)

    residual = nx.algorithms.flow.preflow_push(graph, source, sink)
    flow = residual.graph["flow_value"]
    reachable, stack = {source}, [source]
    while stack:
        u = stack.pop()
        for v, e in residual[u].items():
            if e["flow"] < e["capacity"] and v not in reachable:
                reachable.add(v)
                stack.append(v)
    assert sink not in reachable
    kept = common | (set(L) & reachable) | (set(R) - reachable)

    # Check the dual certificate directly on original conflict arcs.
    received = dict.fromkeys(R, 0)
    sent = 0
    for s in L:
        row = 0
        for t in graph.successors(s):
            f = residual[s][t]["flow"]
            assert isinstance(f, int) and 0 <= f < inf
            row += f
            received[t] += f
        assert row == residual[source][s]["flow"] <= weights[s]
        sent += row
    assert all(received[t] == residual[t][sink]["flow"] <= weights[t] for t in R)
    assert sent == flow == weight(P | Q) - weight(kept)

    # Independently check all retained type pairs, including each diagonal.
    types = sorted(kept)
    arr = np.array(types, dtype=np.int16)
    sizes = np.array(blocks, dtype=np.int16)
    minima = [n+1, n+1]
    witnesses = [None, None]
    for s, row in zip(types, arr):
        delta = arr + row - sizes
        for k, values in enumerate((np.maximum(delta, 0).sum(axis=1),
                                    np.maximum(-delta, 0).sum(axis=1))):
            idx = int(values.argmin())
            if int(values[idx]) < minima[k]:
                minima[k] = int(values[idx])
                witnesses[k] = (s, types[idx])
    assert min(minima) >= 2

    print(f"\nn={n}, P_{a} and P_{a+2}, blocks={blocks}")
    print("M =", M, "maximizing m =", [m for m in benchmark if benchmark[m] == M])
    print("exclusive type counts L,R =", (len(L), len(R)), "conflict edges =",
          graph.number_of_edges()-len(L)-len(R))
    print("weights L,R,common,union =", (weight(L), weight(R), weight(common), weight(P | Q)))
    print("verified flow = min cover =", flow, "retained weight =", weight(kept),
          "gain =", weight(kept)-M)
    print("min I,O =", tuple(minima), "attaining type pairs =", witnesses)
    print("retained type count =", len(kept), "equals P =", kept == P, "equals Q =", kept == Q)
    print("Exact retained list (i,x,y,z,j): middle bits -> inclusive (i range, j ranges)")
    for bits in product(range(2), repeat=3):
        rows = [spans(j for j in range(a+1) if (i, *bits, j) in kept) for i in range(a+1)]
        rectangles = []
        for ranges, group in groupby(enumerate(rows), lambda pair: pair[1]):
            indices = [i for i, _ in group]
            if ranges:
                rectangles.append(((indices[0], indices[-1]), ranges))
        print("".join(map(str, bits)), rectangles)

for a in (12, 14, 16):
    experiment(a)
```
