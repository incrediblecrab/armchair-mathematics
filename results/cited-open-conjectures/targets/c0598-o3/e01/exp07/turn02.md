```python
from itertools import combinations, product
from functools import reduce
from operator import or_

def subsets(q):
    return list(combinations(range(1, q + 1), 2))

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def examine(m, n, targets):
    V = list(product(subsets(m), subsets(n)))
    N = len(V)
    full = (1 << N) - 1
    closed = [sum(1 << j for j, (u, v) in enumerate(V)
                  if a == u or bool(set(a) & set(u)) == bool(set(b) & set(v)))
              for a, b in V]
    moves = [tuple(bits(s)) for s in closed]
    assert all((closed[i] >> j & 1) == (closed[j] >> i & 1)
               for i in range(N) for j in range(N))
    seen = 1
    while True:
        new = reduce(or_, (closed[i] for i in bits(seen)), seen)
        if new == seen:
            break
        seen = new
    assert seen == full

    # Count induced ordered paths from a fixed root without Venn pruning.
    counts = [0] * (max(targets) + 1)
    def paths(v, available, length):
        counts[length] += 1
        if length == max(targets):
            return
        onward = available & ~closed[v]
        for j in bits(available & closed[v] & ~(1 << v)):
            paths(j, onward, length + 1)
    paths(0, full, 1)
    print("J", (2, m, n), "order", N, "degree", len(moves[0])-1,
          "rooted path counts from order 1:", counts[1:])
    assert all(counts[k] == 0 for k in targets)

    # Minimize a one-move winning placement. Vertex-transitivity fixes cop 1.
    for h in range(1, min(targets)-2):
        D = next(((0,) + C for C in combinations(range(1, N), h-1)
                  if reduce(or_, (closed[i] for i in C), closed[0]) == full), None)
        if D is not None:
            print("minimum dominating placement", h, [V[i] for i in D],
                  "covered", reduce(or_, (closed[i] for i in D)).bit_count())
            break
    else:
        print("no dominating placement within smallest target budget")

    # W[C] is the robber mask caught within t cop turns from placement C.
    # A non-immediate win needs a legal joint move after which *every*
    # closed-neighborhood reply is in the preceding winning mask.
    for h in (1, 2):
        configs = list(product(range(N), repeat=h))
        base = [reduce(or_, (closed[i] for i in C)) for C in configs]
        W = base[:]
        t = 1
        while full not in W:
            good = {s: sum(1 << r for r in range(N) if not (closed[r] & ~s))
                    for s in set(W)}
            reachable = [good[s] for s in W]
            for p in range(h):
                stride = N**(h-1-p)
                reachable = [reduce(or_, (reachable[idx + (j-C[p])*stride]
                                          for j in moves[C[p]]))
                             for idx, C in enumerate(configs)]
            nxt = [s | z for s, z in zip(base, reachable)]
            assert all((x & ~y) == 0 for x, y in zip(W, nxt))
            if W == nxt:
                break
            W = nxt
            t += 1
        print("cops", h, "turn horizon", t, "winning placements", W.count(full),
              "of", len(configs), "best robber coverage", max(s.bit_count() for s in W),
              "example", [V[i] for i in configs[W.index(full)]] if full in W else None)
        if full in W:
            break

for m, n, targets in [(4, 4, (6, 7, 8)), (4, 5, (7, 8)), (5, 4, (8,))]:
    examine(m, n, targets)
```
