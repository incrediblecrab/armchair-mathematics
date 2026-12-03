```python
from itertools import combinations, permutations
from math import factorial
from time import monotonic
import numpy as np

# On three pentagon classes, the two leaves (0 and 2) are blue
# to each other; the center (1) is red to both. Test every such order.
P = (0, 8, 1, 7, 2, 6, 3, 5, 4)
orient = (P, tuple(8-i for i in P))
words = []
for c in combinations(range(12), 4):
    rest = sorted(set(range(12)) - set(c))
    for l in combinations(rest, 4):
        w = bytearray([2]*12)
        for i in c: w[i] = 1
        for i in l: w[i] = 0
        words.append(bytes(w))

W = np.frombuffer(b"".join(words), dtype=np.uint8).reshape(-1, 12)
live = np.ones(len(W), dtype=bool)
for s in combinations(range(12), 9):
    for p in orient:
        path = [s[i] for i in p]
        red = np.ones(len(W), dtype=bool)
        for u, v in zip(path, path[1:]):
            red &= (W[:, u] ^ W[:, v]) != 2
        live &= ~red
good = [w for w, ok in zip(words, live) if ok]
print("Three-class orders:", len(words), "avoiding both orientations:", len(good))

def signature(w):
    return tuple(dict.fromkeys(w))

sigs = {(signature(w), signature(w[::-1])) for w in good}
triples = [((c-2) % 5, c, (c+2) % 5) for c in range(5)]
def project(p, t):
    return tuple(t.index(x) for x in p if x in t)

orders = list(permutations(range(5)))
compatible = [(p, q) for p in orders if p[0] == 0 for q in orders
              if all((project(p, t), project(q, t)) in sigs for t in triples)]
print("Compatible first/last occurrence-order pairs (first label fixed to 0):",
      len(compatible), "of", 24*120, flush=True)

if compatible:
    # Each projection of a full avoiding word must be one of the good words.
    prefixes = {w[:k] for w in good for k in range(13)}
    first_orders = {p for p, q in compatible}
    first_prefixes = {p[:k] for p in first_orders for k in range(6)}
    maps = [[(j, bytes([t.index(x)])) for j, t in enumerate(triples) if x in t]
            for x in range(5)]
    S = np.array(list(combinations(range(20), 9)), dtype=np.int16)
    T = np.array(list(combinations(range(20), 3)), dtype=np.int16)
    deadline = monotonic() + 180
    nodes = leaves = 0
    witness = None
    depth_counts = [0]*21

    def search(w, counts, first, projections):
        global nodes, leaves, witness
        nodes += 1
        depth_counts[len(w)] += 1
        if nodes % 8192 == 0 and monotonic() >= deadline:
            raise TimeoutError
        if len(w) == 20:
            leaves += 1
            a = np.array(w, dtype=int)
            blue = np.isin((a[:, None]-a[None, :]) % 5, (1, 4))
            paths = [int((~blue[S[:, p[:-1]], S[:, p[1:]]]).all(axis=1).sum())
                     for p in orient]
            triangles = int((blue[T[:, 0], T[:, 1]] & blue[T[:, 1], T[:, 2]]
                             & blue[T[:, 0], T[:, 2]]).sum())
            if paths == [0, 0] and triangles == 0:
                witness = w
                print("WITNESS word:", w, "blue edges:",
                      list(zip(*np.triu(blue, 1).nonzero())),
                      "path counts:", paths, "of", len(S),
                      "triangle count:", triangles, "of", len(T), flush=True)
            return
        for x in range(5):
            if counts[x] == 4:
                continue
            f = first if counts[x] else first + (x,)
            if f not in first_prefixes:
                continue
            h = projections.copy()
            for j, symbol in maps[x]:
                h[j] += symbol
                if h[j] not in prefixes:
                    break
            else:
                counts[x] += 1
                search(w + (x,), counts, f, h)
                counts[x] -= 1
                if witness is not None:
                    return

    try:
        search((), [0]*5, (), [b""]*5)
        print("Balanced pentagon decision:", "SAT" if witness else "UNSAT")
    except TimeoutError:
        print("Balanced pentagon DFS incomplete; no UNSAT inference.")
    print("Nodes by prefix length:", depth_counts, "complete words tested:", leaves)
else:
    print("Balanced pentagon decision: UNSAT already from three-class signatures.")
print("Total labeled balanced orders before symmetry or pruning:", factorial(20)//factorial(4)**5)
```
