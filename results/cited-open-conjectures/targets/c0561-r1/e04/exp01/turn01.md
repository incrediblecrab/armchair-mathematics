```python
from itertools import product, permutations
from collections import Counter, defaultdict
from math import comb, prod
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

start = monotonic()
V = list(product(range(7), repeat=3))
N = len(V)
index = {v: i for i, v in enumerate(V)}
W = np.array([prod(comb(6, x) for x in v) for v in V], dtype=np.int32)
bound = comb(18, 7)
full = (1 << N) - 1
assert N == 343 and int(W.sum()) == 2**18 and bound == 31824

priority = [(2, 3, 3), (3, 2, 3), (3, 3, 2)]
shapes = priority + sorted((s for s in V if sum(s) == 8 and s not in priority),
                           key=lambda s: (max(s) - min(s), s))
assert len(shapes) == 36
boxes = {}
for s in shapes:
    boxes[s] = {}
    for t in product(*(range(x + 1) for x in s)):
        ranges = [range(y, y + 7 - x) for x, y in zip(s, t)]
        boxes[s][t] = sum(1 << index[v] for v in product(*ranges))

# Identify equivalent search nodes, not equivalent vectors within an antichain.
group = list(product(permutations(range(3)), (False, True)))
def image_box(s, t, p, flip):
    return boxes[tuple(s[i] for i in p)][
        tuple(s[i] - t[i] if flip else t[i] for i in p)]
box_images = {s: {t: tuple(image_box(s, t, p, f) for p, f in group)
                  for t in boxes[s]} for s in shapes}

# Weighted Dilworth network. Infinite arcs force L_v -> R_u for v < u
# by routing through right vertices, even when intermediate vectors are deleted.
src, dst = 2*N, 2*N + 1
inf = int(W.sum()) + 1
edges = []
greater = []
for i, v in enumerate(V):
    edges.extend([(src, i, int(W[i])), (N+i, dst, int(W[i]))])
    greater.append(sum(1 << j for j, u in enumerate(V)
                       if u != v and all(x <= y for x, y in zip(v, u))))
    for k in range(3):
        if v[k] < 6:
            u = list(v)
            u[k] += 1
            j = index[tuple(u)]
            edges.extend([(i, N+j, inf), (N+i, N+j, inf)])
r, c, data = zip(*edges)
cap = csr_matrix((np.array(data, dtype=np.int32), (r, c)), shape=(dst+1, dst+1))
cap.sort_indices()
leftpos = np.arange(cap.indptr[src], cap.indptr[src+1])
rightpos = cap.indptr[N+1:2*N+1] - 1
assert np.array_equal(cap.indices[leftpos], np.arange(N))
assert np.all(cap.indices[rightpos] == dst)

def optimum(host):
    live = np.unpackbits(np.frombuffer(host.to_bytes((N+7)//8, "little"),
                                       dtype=np.uint8), bitorder="little")[:N]
    w = W * live
    cap.data[leftpos] = w
    cap.data[rightpos] = w
    flow = maximum_flow(cap, src, dst, method="dinic")
    width = int(w.sum()) - int(flow.flow_value)
    residual = cap - flow.flow
    residual.eliminate_zeros()
    seen = np.zeros(dst+1, dtype=bool)
    seen[breadth_first_order(residual, src, directed=True,
                             return_predecessors=False)] = True
    assert not seen[dst]
    ids = np.flatnonzero(live & seen[:N] & ~seen[N:2*N]).tolist()
    A = sum(1 << i for i in ids)
    assert A & ~host == 0 and all(not (greater[i] & A) for i in ids)
    assert sum(int(W[i]) for i in ids) == width
    return width, A

layer7 = sum(1 << i for i, v in enumerate(V) if sum(v) == 7)
assert sum(int(W[i]) for i, v in enumerate(V) if sum(v) == 7) == bound
assert all(not (layer7 & boxes[s][s]) for s in shapes)

cache, first = {}, {}
nodes, prunes, hits, splits = Counter(), Counter(), Counter(), Counter()
prune_max = defaultdict(int)

class Witness(Exception):
    pass

def search(images, depth):
    if monotonic() - start > 265:
        raise TimeoutError
    key = min(images)
    if key in cache:
        hits[depth] += 1
        return cache[key]
    width, A = optimum(images[0])
    nodes[depth] += 1
    cache[key] = width
    if depth == 0:
        assert width == comb(18, 9)
        print("root width", width, flush=True)
    if width <= bound:
        prunes[depth] += 1
        prune_max[depth] = max(prune_max[depth], width)
        return width

    for s in shapes:
        if all(A & b for b in boxes[s].values()):
            splits[depth, s] += 1
            for t, orbit in box_images[s].items():
                child = tuple(h & ~b for h, b in zip(images, orbit))
                assert child[0] != images[0]
                child_width = search(child, depth + 1)
                if depth == 0:
                    first[t] = child_width
            return width

    missing = {s: next(t for t, b in boxes[s].items() if not (A & b))
               for s in shapes}
    raise Witness(width, [v for i, v in enumerate(V) if (A >> i) & 1], missing)

try:
    search((full,) * len(group), 0)
    print("EXHAUSTED; exact maximum with VCdim <= 7:", bound,
          "(attained by the complete 7-layer)")
except Witness as ans:
    weight, vectors, missing = ans.args
    print("COUNTEREXAMPLE weight:", weight, "vectors:", vectors)
    print("missing trace by ordered shape:", sorted(missing.items()))
except TimeoutError:
    print("PARTIAL: time budget reached; unresolved branches remain")
print("distinct widths computed by depth:", sorted(nodes.items()))
print("pruned by depth:", sorted(prunes.items()), "largest pruned widths:", sorted(prune_max.items()))
print("symmetry/cache hits by depth:", sorted(hits.items()))
print("split counts (depth, ordered shape):", sorted(splits.items()))
print("completed root branches, width histogram:", sorted(Counter(first.values()).items()))
print("root traces with surviving width:", sorted((t, w) for t, w in first.items() if w > bound))
```
