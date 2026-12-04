```python
from collections import Counter, deque
from functools import lru_cache
import random
import networkx as nx

M, X, SEED = 12, 11, 31512
IDENT = tuple(range(M))
ALL = (1 << M) - 1
BIT = tuple(1 << g for g in IDENT)

def swap(r, c):
    return r[:c] + (r[c+1], r[c]) + r[c+2:]

@lru_cache(maxsize=65536)
def neighbors(r):
    return tuple(swap(r, c) for c in range(M-1))

@lru_cache(maxsize=131072)
def rr(a, b):
    # Return agent 1's bundle; agent 2 receives its complement.
    used = own = p = q = 0
    for _ in range(6):
        while used & BIT[a[p]]:
            p += 1
        g = BIT[a[p]]
        own |= g
        used |= g
        p += 1
        while used & BIT[b[q]]:
            q += 1
        used |= BIT[b[q]]
        q += 1
    return own

def prefixes(r):
    z, out = 0, []
    for g in r[:-1]:
        z |= BIT[g]
        out.append(z)
    return tuple(out)

def down_then_up(edges, borda_only):
    # Product BFS: phase 0 needs a downward crossing; phase 1 needs an upward one.
    start = (0, 0)
    todo, parent = deque([start]), {start: None}
    while todo:
        key = todo.popleft()
        u, phase = key
        for v, i, c, direction, best in edges[u]:
            if borda_only and not best:
                continue
            step = (i+1, c+1)
            if phase == 1 and direction == -1:
                path = [step]
                while parent[key] is not None:
                    key, prevstep = parent[key]
                    path.append(prevstep)
                return tuple(reversed(path))
            nxt = (v, int(phase == 1 or direction == 1))
            if nxt not in parent:
                parent[nxt] = (key, step)
                todo.append(nxt)
    return None

rng = random.Random(SEED)
perms, seen = [], set()
while len(perms) < 256:
    p = tuple(rng.sample(range(11), 11))
    if p not in seen:
        seen.add(p)
        perms.append(p)

cyclic_examples, ordinal_examples, borda_examples = [], [], []
for k in (1, 3, 5):  # one-based upper slot
    for slot in (k, k+1):
        stats = Counter()
        for sample, p in enumerate(perms):
            b0 = p[:slot-1] + (X,) + p[slot-1:]
            truth = (IDENT, b0)
            top = tuple(prefixes(r) for r in truth)

            @lru_cache(None)
            def borda(i, mask):
                # Singleton utilities 11,10,...,0 in true order.
                return sum((mask & h).bit_count() for h in top[i])

            states = [truth]
            idx = {truth: 0}
            edges = []
            nd = nu = 0
            for u, (a, b) in enumerate(states):
                assert a[-1] == X and b.index(X) in (k-1, k)
                base = rr(a, b)
                assert not base & BIT[X]
                row = []
                for i, current in enumerate((a, b)):
                    old = base if i == 0 else ALL ^ base
                    ns = neighbors(current)
                    bundles = ([rr(t, b) for t in ns] if i == 0 else
                               [ALL ^ rr(a, t) for t in ns])
                    # Best-response comparison includes staying and all 11 cuts.
                    bestval = max(borda(i, s) for s in [old, *bundles])
                    for c, (t, new) in enumerate(zip(ns, bundles)):
                        if new == old:
                            continue
                        gain, loss = new & ~old, old & ~new
                        if not any((gain & h).bit_count() > (loss & h).bit_count()
                                   for h in top[i]):
                            continue
                        if i == 0:
                            assert t[-1] == X
                        elif t.index(X) not in (k-1, k):
                            continue
                        st = (t, b) if i == 0 else (a, t)
                        if st not in idx:
                            idx[st] = len(states)
                            states.append(st)
                        d = (t.index(X) - b.index(X)) if i == 1 else 0
                        nd += d == 1
                        nu += d == -1
                        best = borda(i, new) == bestval and bestval > borda(i, old)
                        row.append((idx[st], i, c, d, best))
                edges.append(row)

            graph = nx.DiGraph()
            graph.add_nodes_from(range(len(states)))
            graph.add_edges_from((u, e[0]) for u, row in enumerate(edges) for e in row)
            cyclic = [cc for cc in nx.strongly_connected_components(graph) if len(cc) > 1]
            spanning = [cc for cc in cyclic if len({states[u][1].index(X) for u in cc}) == 2]
            stats.update(truths=1, profiles=len(states), edges=graph.number_of_edges(),
                         down_edges=nd, up_edges=nu, truths_down=int(nd > 0),
                         truths_up=int(nu > 0), cyclic_SCCs=len(cyclic),
                         spanning_SCCs=len(spanning))
            if spanning:
                cyclic_examples.append((k, slot, sample, b0, sorted(map(len, spanning))))
            if not cyclic:
                stats["longest_DAG_path"] = max(stats["longest_DAG_path"],
                                                  nx.dag_longest_path_length(graph))
            if nd and nu:
                path = down_then_up(edges, False)
                if path is not None:
                    stats["ordinal_down_then_up"] += 1
                    ordinal_examples.append((len(path), k, slot, sample, b0, path))
                    bp = down_then_up(edges, True)
                    if bp is not None:
                        stats["Borda_down_then_up"] += 1
                        borda_examples.append((len(bp), k, slot, sample, b0, bp))
            borda.cache_clear()
        print("window", (k, k+1), "truthful_slot", slot, dict(stats), flush=True)

print("spanning SCC examples:", cyclic_examples[:8])
print("shortest ordinal down-then-up examples:", sorted(ordinal_examples)[:5])
print("shortest Borda down-then-up examples:", sorted(borda_examples)[:3])
if borda_examples:
    _, k, slot, sample, b0, path = min(borda_examples)
    r = [IDENT, b0]
    tops = tuple(prefixes(t) for t in r)
    print("Borda replay: agent, one-based cut, payoff [stay, cut 1,...,cut 11]")
    for agent, cut in path:
        i = agent-1
        scores = []
        for t in (r[i], *neighbors(r[i])):
            mask = rr(t, r[1]) if i == 0 else ALL ^ rr(r[0], t)
            scores.append(sum((mask & h).bit_count() for h in tops[i]))
        assert scores[cut] == max(scores) and scores[cut] > scores[0]
        print(agent, cut, scores)
        r[i] = swap(r[i], cut-1)
```
