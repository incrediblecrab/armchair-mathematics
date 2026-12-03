```python
from collections import Counter
from fractions import Fraction
import networkx as nx
import numpy as np

# Integer labels are exactly the breadth-first, within-level lexicographic ranks.
def parent(v, d):
    return max(0, (v - 2) // (d - 1))

def children(v, d):
    return range(1, d + 1) if not v else range((d-1)*v + 2, (d-1)*v + d + 1)

def path(a, b, d):
    left, right = [], []
    while a != b:
        if a > b:
            left.append(a)
            a = parent(a, d)
        else:
            right.append(b)
            b = parent(b, d)
    return left + [a] + right[::-1]

def outward(v, blocked, d):
    return [u for u in ([parent(v, d)] if v else []) + list(children(v, d))
            if u != blocked]

def embed(G, d):
    root = min(v for v in G if G.degree[v] == 1)
    stack, V = [(root, None, 0)], set()
    while stack:
        v, prev, label = stack.pop()
        V.add(label)
        nxt = sorted(u for u in G[v] if u != prev)
        slots = list(reversed(children(label, d)))
        assert len(slots) >= len(nxt)
        stack.extend((u, v, w) for u, w in zip(nxt, slots))
    return V

def matrix(V, d):
    return np.array([[len(path(a, b, d))-1 for b in V] for a in V], dtype=object)

def bounds(D):
    x = np.ones(len(D), dtype=object)
    while True:
        y = D @ x
        ratios = [Fraction(a, b) for a, b in zip(y, x)]
        yield min(ratios), max(ratios)
        x = y

def step(V, d):
    x = next(i for i in range(len(V)) if i not in V)
    y = max(V)
    p = path(x, y, d)
    h = (len(p)-1)//2
    if len(p) % 2 == 0:
        k = 1
        a, b = p[h:h+2]
        ablock, bblock = b, a
    else:
        k = 2
        a, b = p[h-1], p[h+1]
        ablock = bblock = p[h]
    # Choose the isomorphism of rooted sides to pair y with x. Along
    # their distinguished paths, pair the distinguished children first.
    yp, xp = path(b, y, d), path(a, x, d)
    assert len(yp) == len(xp)
    designated = dict(zip(yp[:-1], zip(yp[1:], xp[1:])))
    partners = {}
    preferred_count = 0
    for v in V:
        if ablock not in path(a, v, d):
            preferred_count += 1
        q = path(b, v, d)
        if bblock in q:
            continue
        t, prevs, prevt = a, bblock, ablock
        for s, u in zip(q, q[1:]):
            sc, tc = outward(s, prevs, d), outward(t, prevt, d)
            if s in designated:
                su, tu = designated[s]
                sc.remove(su)
                tc.remove(tu)
                sc.insert(0, su)
                tc.insert(0, tu)
            nextt = tc[sc.index(u)]
            prevs, prevt, t = s, t, nextt
        partners[v] = t
    assert partners[y] == x and len(set(partners.values())) == len(partners)
    movers = {v: t for v, t in partners.items() if t not in V}
    W = (V - movers.keys()) | set(movers.values())
    equal_depth = len(path(0, x, d)) == len(path(0, y, d))
    assert all(t < v for v, t in movers.items())
    assert all((len(path(0, t, d)) == len(path(0, v, d))) if equal_depth
               else (len(path(0, t, d)) < len(path(0, v, d))) for v, t in movers.items())
    assert len(W) == len(V) and set(range(x+1)) <= W
    assert all(parent(v, d) in W for v in W if v)
    doubled = len(partners) - len(movers)
    if doubled == preferred_count:
        perm = partners | {t: v for v, t in partners.items()}
        old = sorted(V)
        image = [perm.get(v, v) for v in old]
        assert set(image) == W and np.array_equal(matrix(old, d), matrix(image, d))
        return W, (k, equal_depth, "isometry"), 0
    for j, ((lo, hi), (lp, up)) in enumerate(zip(bounds(matrix(sorted(V), d)),
                                                  bounds(matrix(sorted(W), d)))):
        if up < lo:
            return W, (k, equal_depth, "strict decrease"), j
        if hi < lp or j == 40:
            raise AssertionError((d, sorted(V), sorted(W), lo, hi, lp, up))

outcomes, degree_counts, strict_steps = Counter(), Counter(), Counter()
longest = 0
example = None
for n in (11, 12, 13):
    for G in nx.nonisomorphic_trees(n):
        d = max(dict(G.degree()).values())
        if d < 3:
            continue
        degree_counts[n, d] += 1
        V = embed(G, d)
        history = []
        while V != set(range(n)):
            W, kind, j = step(V, d)
            outcomes[kind] += 1
            if kind[2] == "strict decrease":
                strict_steps[j] += 1
            history.append((kind, j))
            V = W
            assert len(history) <= n
        longest = max(longest, len(history))
        if example is None and d == 3 and {kind[0] for kind, j in history if j} == {1, 2}:
            example = (n, d, sorted(tuple(sorted(e)) for e in G.edges()), history)
    print("n =", n, "trees compressed =", sum(v for (m, d), v in degree_counts.items() if m == n))
print("Counts by (reflection k, equal endpoint depth, outcome):")
for key, value in sorted(outcomes.items()):
    print(key, value)
print("First separating power j:", sorted(strict_steps.items()))
print("Longest chain:", longest)
print("Example using both strict reflection types:", example)
```
