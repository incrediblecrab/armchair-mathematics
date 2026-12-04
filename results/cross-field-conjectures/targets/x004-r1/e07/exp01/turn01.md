```python
from collections import Counter, deque
from functools import cache
import random
import networkx as nx

rng = random.Random(315)

def sample_truth(k):
    # a_j = 2j, b_j = 2j+1. Bit 2j+i flips agent i's pair j (i=0,1).
    blocks = []
    for i in range(2):
        order = list(range(k))
        rng.shuffle(order)
        row = []
        for j in order:
            x, y = (2*j, 2*j+1) if i == 0 else (2*j+1, 2*((j+1) % k))
            if rng.getrandbits(1):
                x, y = y, x
            row.append((2*j+i, x, y))
        blocks.append(tuple(row))
    return tuple(blocks)

def search(k, blocks):
    m = 2*k
    full = (1 << m) - 1
    owner_bits = [sum(1 << q for q, _, _ in row) for row in blocks]

    @cache
    def report(i, own_flips):
        return tuple(g for q, x, y in blocks[i]
                     for g in ((y, x) if own_flips & (1 << q) else (x, y)))

    truth = tuple(report(i, 0) for i in range(2))
    tops = [[], []]
    for i in range(2):
        assert sorted(truth[i]) == list(range(m))
        mask = 0
        for g in truth[i][:-1]:
            mask |= 1 << g
            tops[i].append(mask)

    @cache
    def rr(s):
        rows = [report(i, s & owner_bits[i]) for i in range(2)]
        pos = [0, 0]
        used = first = 0
        for turn in range(m):
            i = turn % 2
            while used & (1 << rows[i][pos[i]]):
                pos[i] += 1
            pick = 1 << rows[i][pos[i]]
            used |= pick
            if i == 0:
                first |= pick
            pos[i] += 1
        assert used == full and first.bit_count() == k
        return first, full ^ first

    graph = nx.DiGraph()
    graph.add_node(0)
    todo = deque([0])
    undo_edges = 0
    while todo:
        s = todo.popleft()
        before = rr(s)
        for q in range(m):
            i = q % 2
            t = s ^ (1 << q)
            a, b = before[i], rr(t)[i]
            if a == b or not any((b & h).bit_count() > (a & h).bit_count()
                                 for h in tops[i]):
                continue
            if t not in graph:
                todo.append(t)
            graph.add_edge(s, t)
            undo_edges += bool(s & (1 << q))

    # From truth, test both two-lap words at every possible starting pair.
    word_max = []
    full_words = 0
    for direction in (1, -1):
        best = 0
        for start in range(m):
            s = length = 0
            for step in range(2*m):
                q = (start + direction*step) % m
                t = s ^ (1 << q)
                if not graph.has_edge(s, t):
                    break
                s = t
                length += 1
            best = max(best, length)
            if length == 2*m:
                assert s == 0
                full_words += 1
        word_max.append(best)

    cyclic = [c for c in nx.strongly_connected_components(graph) if len(c) > 1]
    witness = None
    if cyclic:
        c = min(cyclic, key=lambda nodes: (len(nodes), min(nodes)))
        edges = nx.find_cycle(graph.subgraph(c), source=min(c))
        cycle = [edges[0][0]] + [t for _, t in edges]
        prefix = nx.shortest_path(graph, 0, cycle[0])
        witness = dict(truth=truth, prefix_masks=prefix, cycle_masks=cycle)

    stats = Counter(vertices=len(graph), edges=graph.number_of_edges(),
                    immobile_truths=int(graph.out_degree(0) == 0),
                    undo_edges=undo_edges, truths_with_undo=int(undo_edges > 0),
                    cyclic_truths=int(bool(cyclic)), nontrivial_SCCs=len(cyclic),
                    full_two_lap_words=full_words)
    maxima = dict(vertices=len(graph), SCC_size=max(map(len, cyclic), default=0),
                  longest_DAG_path=0 if cyclic else nx.dag_longest_path_length(graph),
                  forward_word_prefix=word_max[0], reverse_word_prefix=word_max[1])
    rr.cache_clear()
    report.cache_clear()
    return stats, maxima, witness

for k, trials in ((6, 256), (7, 64), (8, 16)):
    totals, maxima = Counter(), Counter()
    witnesses = []
    for trial in range(trials):
        stats, mx, witness = search(k, sample_truth(k))
        totals.update(stats)
        for key, value in mx.items():
            maxima[key] = max(maxima[key], value)
        if witness is not None and len(witnesses) < 3:
            witnesses.append((trial, witness))
    print("k", k, "truths", trials, "totals", dict(totals), "maxima", dict(maxima))
    for trial, witness in witnesses:
        print("candidate (not utility-certified)", "k", k, "zero-based trial", trial, witness)
```
