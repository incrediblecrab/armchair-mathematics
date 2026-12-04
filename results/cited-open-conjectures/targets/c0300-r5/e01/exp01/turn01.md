```python
from fractions import Fraction as F
from functools import cache
from itertools import pairwise

def mwis(adj, weights):
    @cache
    def best(mask):
        if not mask:
            return 0
        bit = mask & -mask
        v = bit.bit_length() - 1
        rest = mask ^ bit
        return max(best(rest), weights[v] + best(rest & ~adj[v]))
    return best((1 << len(adj)) - 1)

def path_layers(N, d, length):
    # Possible overlaps with a fixed target d-set at each distance from it.
    layers = [{d}]
    for _ in range(length):
        layers.append({
            y for x in layers[-1]
            for y in range(max(0, 3*d - N - x), d - x + 1)
        })
    return layers

def certify(k, j):
    n = 4 + 2*k + 2*j
    P = [0, *range(4, 4 + 2*k), 1]
    R = [2, *range(4 + 2*k, n), 3]
    edges = [(a, b) for a in (0, 1) for b in (2, 3)]
    edges += list(pairwise(P)) + list(pairwise(R))
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    cycle = set(P) | {2}
    alpha = mwis(adj, [1] * n)
    cycle_alpha = mwis(adj, [int(v in cycle) for v in range(n)])
    whole, odd = F(n, alpha), F(len(cycle), cycle_alpha)
    q = max(whole, odd)  # Lower bound from two exact independent-set objectives.

    # Attempt to attain that lower bound, without assuming the path formula.
    N, d = q.numerator, q.denominator
    palette = set(range(1, N + 1))
    colors = {}
    offset = 1
    for path in (P, R):
        L = len(path) - 1
        layers = path_layers(N, d, L)
        r = max(layers[L])
        S = set(range(offset, offset + d))
        T = set(range(offset + d - r, offset + 2*d - r))
        assert S | T <= palette
        offset += 2*d - r
        colors[path[0]] = S
        for i in range(1, L + 1):
            inside, outside = sorted(T - S), sorted(palette - (S | T))
            y = min(y for y in layers[L-i]
                    if y <= len(inside) and d-y <= len(outside))
            S = set(inside[:y] + outside[:d-y])
            colors[path[i]] = S
        assert S == T

    assert all(len(colors[v]) == d for v in range(n))
    assert all(colors[a].isdisjoint(colors[b]) for a, b in edges)
    assert q == max(2 + F(2, k+j+1), 2 + F(1, k+1))
    assert alpha == k+j+1 and 8*alpha-3*n == 2*(k+j)-4
    if (k, j) == (1, 1):
        print("Tight certificate: vertex color sets in order along each path:",
              [[sorted(colors[v]) for v in path] for path in (P, R)])
    return n, alpha, whole, odd, q, 8*alpha-3*n

rows = {(k, j): certify(k, j) for j in range(1, 17) for k in range(1, j+1)}
print("Exactly certified parameter pairs:", len(rows))
for pair in [(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (2, 4), (16, 16)]:
    print(pair, "n, alpha, whole bound, cycle bound, chi_f, gap:",
          *map(str, rows[pair]))
peak = max(row[4] for row in rows.values())
print("Maximum chi_f:", peak, "attained at:", [p for p, r in rows.items() if r[4] == peak])
```
