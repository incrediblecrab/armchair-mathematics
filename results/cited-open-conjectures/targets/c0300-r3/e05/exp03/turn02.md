```python
import itertools as it
import time
import networkx as nx
from collections import Counter

def graph6(G):
    return nx.to_graph6_bytes(G, header=False).strip().decode()

cores = [nx.from_graph6_bytes(s) for s in
         (b"OqMB?KO?G@?A?B?@?AO?B", b"OqMB?KO?GP?A?B?@?AO?B")]
target = Counter({21:1, 22:3, 23:1, 24:1})
counts = Counter(G.number_of_edges() for G in cores)
start = time.monotonic()

def record(G):
    m = G.number_of_edges()
    if counts[m] >= target[m] or not nx.is_connected(G) or not nx.check_planarity(G)[0]:
        return
    if any(H.number_of_edges() == m and nx.is_isomorphic(G,H) for H in cores):
        return
    assert max(map(len,nx.find_cliques(nx.complement(G)))) == 6
    assert max(dict(G.degree()).values()) <= 3 and not any(nx.triangles(G).values())
    cores.append(G.copy())
    counts[m] += 1
    print("new core", m, repr(graph6(G)), flush=True)

def search(lengths, budget):
    B = nx.Graph()
    B.add_nodes_from(range(16))
    offset = 0
    for k in lengths:
        B.add_edges_from((offset+i, offset+(i+1)%k) for i in range(k))
        offset += k
    edges = [(i,j) for i,j in it.combinations(range(16),2)
             if not B.has_edge(i,j) and set(B[i]).isdisjoint(B[j])]
    em = [(1<<i)|(1<<j) for i,j in edges]
    conflicts = [sum(1<<j for j,y in enumerate(em) if x&y) for x in em]
    bad = []
    for S in it.combinations(range(16),7):
        U = set(S)
        if all(U.isdisjoint(B[i]) for i in S):
            bits = sum(1<<i for i in S)
            bad.append(sum(1<<j for j,x in enumerate(em) if bits&x == x))
    killed = [sum(1<<j for j,opt in enumerate(bad) if opt & (1<<i))
              for i in range(len(edges))]
    deadline = time.monotonic()+budget
    chosen = []
    nodes = 0

    def visit(avail, uncovered):
        nonlocal nodes
        nodes += 1
        if nodes%1024 == 0 and time.monotonic() > deadline:
            raise TimeoutError
        if len(cores) == 6:
            return
        if not uncovered:
            if counts[16+len(chosen)] < target[16+len(chosen)]:
                G = B.copy()
                G.add_edges_from(edges[j] for j in chosen)
                record(G)
            opts = avail
        else:
            opts = 0
            fewest = 100
            u = uncovered
            while u:
                bit = u & -u
                u -= bit
                possible = avail & bad[bit.bit_length()-1]
                n = possible.bit_count()
                if not n:
                    return
                if n < fewest:
                    opts, fewest = possible, n
                    if n == 1:
                        break
        while opts and len(cores) < 6:
            bit = opts & -opts
            opts -= bit
            i = bit.bit_length()-1
            avail &= ~bit
            chosen.append(i)
            visit(avail & ~conflicts[i], uncovered & ~killed[i])
            chosen.pop()

    try:
        visit((1<<len(edges))-1, (1<<len(bad))-1)
        status = "finished" if len(cores)<6 else "target reached"
    except TimeoutError:
        status = "budget reached"
    print("factor", lengths, status, "search nodes", nodes, flush=True)

for factor in [(16,), (8,8), (5,11), (7,9), (4,12), (6,10), (5,5,6),
               (4,5,7), (4,4,8), (4,6,6), (4,4,4,4)]:
    if len(cores)==6 or time.monotonic()-start > 240:
        break
    search(factor, 18)
print("core inputs:", [graph6(G) for G in cores], flush=True)
```
