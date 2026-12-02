```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import chain, combinations, groupby, permutations, product
from math import comb, prod
from time import monotonic

import networkx as nx
import numpy as np

# Row i lists the tails of the edges entering gate i (source = 0).
# Unconsumed outputs go to the sink. Parallel edges remain distinct.
def canonical(R):
    depth, layers = [0], []
    for v, row in enumerate(R, 1):
        d = 1 + max(depth[p] for p in row)
        depth.append(d)
        if d > len(layers):
            layers.append([])
        layers[d-1].append(v)
    label = [0] * (len(R) + 1)

    def visit(j, first):
        if j == len(layers):
            return ()
        groups = defaultdict(list)
        for v in layers[j]:
            groups[tuple(sorted(label[p] for p in R[v-1]))].append(v)
        keys = sorted(groups)
        prefix = tuple(key for key in keys for _ in groups[key])
        if j+1 == len(layers):
            return prefix
        best = None
        for blocks in product(*(permutations(groups[key]) for key in keys)):
            for idx, v in enumerate(chain.from_iterable(blocks), first):
                label[v] = idx
            suffix = visit(j+1, first+len(prefix))
            if best is None or suffix < best:
                best = suffix
        return prefix + best
    return visit(0, 1)

def reverse(R):
    n = len(R)
    out = [[] for _ in range(n+1)]
    for v, row in enumerate(R, 1):
        for p in row:
            out[p].append(n+1-v)
    return canonical(tuple(
        tuple(sorted(out[v] + [0]*(len(R[v-1])-len(out[v]))))
        for v in range(n, 0, -1)
    ))

def lane_word(w, R):
    owner = [0]*w
    word = []
    for v, row in enumerate(R, 1):
        mask = 0
        for p in row:
            a = owner.index(p)
            owner[a] = v
            mask |= 1 << a
        word.append(mask)
    return tuple(word), owner

def children(R):
    _, owner = lane_word(6, R)
    for size in (2, 3):
        for row in sorted(set(combinations(sorted(owner), size))):
            yield canonical(R+(row,))

def compositions(k, w):
    if w == 1:
        yield (k,)
    else:
        for i in range(k+1):
            for rest in compositions(k-i, w-1):
                yield (i,)+rest

@lru_cache(None)
def states(w, k):
    return np.array(list(compositions(k, w)), dtype=np.int64)

@lru_cache(None)
def grouping(w, k, mask):
    X = states(w, k)
    key = np.zeros(len(X), dtype=np.int64)
    for i in range(w):
        if not (mask >> i) & 1:
            key = key*(k+1) + X[:, i]
    order = np.argsort(key, kind="stable")
    starts = np.r_[0, 1+np.flatnonzero(np.diff(key[order]))]
    group = np.empty_like(order)
    group[order] = np.repeat(np.arange(len(starts)), np.diff(np.r_[starts, len(X)]))
    return order, starts, group

@lru_cache(12000)
def transfer(w, k, word, big):
    if not word:
        return np.ones(len(states(w, k)), dtype=object if big else np.int64)
    f = transfer(w, k, word[:-1], big)
    order, starts, group = grouping(w, k, word[-1])
    return np.add.reduceat(f[order], starts)[group]

def L(w, k, word):
    if k == 0:
        return 1
    bound = comb(k+w-1, w-1)*prod(
        comb(k+b-1, b-1) for b in (m.bit_count() for m in word)
    )
    return int(transfer(w, k, word, bound >= 2**63).sum())

def evaluate(R):
    need = sum(row.count(0) for row in R)
    w = max(4, need)
    word, _ = lane_word(w, R)
    s = sum(len(row)-1 for row in R)
    D = w+s  # d+1
    counts = tuple(L(w, k, word) for k in range(s//2+1))
    h, g = [], []
    for j in range(len(counts)):
        h.append(sum((-1)**i * comb(D, i) * counts[j-i] for i in range(j+1)))
        g.append(h[j] - sum(comb(s-2*a, j-a)*g[a] for a in range(j)))
    return need, w, word, counts, tuple(h), tuple(g)

def nonplanar(w, R):
    sink = len(R)+1
    G = nx.Graph()
    G.add_nodes_from(range(sink+1))
    for v, row in enumerate(R, 1):
        G.add_edges_from((p,v) for p in row)
    _, owner = lane_word(w, R)
    G.add_edges_from((p,sink) for p in owner)
    return not nx.check_planarity(G)[0]

start = monotonic()
level = {()}
for n in range(1, 7):
    nxt = set()
    for R in level:
        nxt.update(children(R))
    level = nxt  # keep both directions here, since growth is at the sink
    eligible = Counter()
    stats = Counter()
    nearest = []
    zero_example = None
    completed = True
    for R in sorted(level):
        if monotonic()-start > 260:
            completed = False
            break
        if R > reverse(R):
            continue
        need, w, word, counts, h, g = evaluate(R)
        for width in range(w, 7):
            eligible[width] += 1  # each extra direct lane is a lattice pyramid
        mixed = len(set(map(len, R))) == 2
        np6 = nonplanar(6, R) if n >= 3 else False
        stats["classes"] += 1
        stats["mixed_nonplanar_at_6"] += int(mixed and np6)
        stats["nonconstant_entries"] += len(g)-1
        stats["zero_entries"] += g[1:].count(0)
        if min(g) < 0:
            print("NEGATIVE: rows, width, lane masks, L, h_prefix, gamma:",
                  R, w, word, counts, h, g, flush=True)
            raise SystemExit
        if mixed and np6 and len(g) >= 3:
            for i in range(2, len(g)):
                item = (Fraction(g[i], h[i]), R, i, w, word, counts, g)
                if g[i] == 0:
                    stats["mixed_nonplanar_zero_i>=2"] += 1
                    if zero_example is None:
                        zero_example = item
                elif len(nearest) < 3 or item < nearest[-1]:
                    nearest = sorted(nearest+[item])[:3]
    print("gates", n, "complete", completed, "forward_classes", len(level),
          "reversal_classes_by_width", dict(eligible), "stats", dict(stats),
          "seconds", round(monotonic()-start, 1), flush=True)
    if zero_example:
        print("nonplanar zero (ratio, rows, i, evaluation_width, masks, L, gamma):",
              zero_example, flush=True)
    for item in nearest:
        print("small positive nonplanar gamma_i/h_i:", item, flush=True)
    if not completed:
        break
```
