```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd

def affine_classes(n):
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    seen = set()
    for a, b in combinations(range(1, n), 2):
        if gcd(n, a, b) != 1 or (a, b) in seen:
            continue
        B = (0, a, b)
        orbit = {
            tuple(sorted((u * (x - r)) % n for x in B if x != r))
            for u in units for r in B
        }
        seen.update(orbit)
        yield a, b, len(orbit)

def independent(values):
    return (len(values) == len(set(values)) and
            (len(values) != 3 or values[0] ^ values[1] ^ values[2] != 0))

def test(n, a, b):
    edges = sorted({tuple(sorted((t, (t+a) % n, (t+b) % n)))
                    for t in range(n)})
    inc = [[] for _ in range(n)]
    adj = [set() for _ in range(n)]
    for e in edges:
        for x in e:
            inc[x].append(e)
            adj[x].update(y for y in e if y != x)
    reasons = Counter()
    for e, f in combinations(inc[0], 2):
        p, q = (x for x in e if x != 0)
        seeds = (set(e) | set(f)) - {0}
        more = sorted(seeds - {p,q})
        local = sorted({h for x in seeds for h in inc[x]})
        labels = None
        for extra in product((1,2,3), repeat=len(more)):
            c = {p:1, q:2, **dict(zip(more, extra))}
            if all(independent([c[x] for x in h if x in c]) for h in local):
                labels = c
                break
        order, reached = [0], {0}
        for x in order:
            for y in sorted(adj[x] - seeds - reached):
                order.append(y)
                reached.add(y)
        connected = len(reached) + len(seeds) == n
        if labels is None or not connected:
            reasons[(labels is not None, connected)] += 1
            continue
        for x in reversed(order):
            for v in range(1,8):
                labels[x] = v
                if all(independent([labels[y] for y in h if y in labels])
                       for h in inc[x]):
                    break
            else:
                raise AssertionError(("greedy failure", n, a, b, x))
        cols = tuple(labels[x] for x in range(n))
        # Direct certificate: eight distinct restriction patterns at every shift.
        for t in range(n):
            triple = (cols[t], cols[(t+a)%n], cols[(t+b)%n])
            assert len({tuple((u & v).bit_count() % 2 for v in triple)
                        for u in range(8)}) == 8
        return cols, None
    return None, tuple(sorted(reasons.items()))

stats = Counter()
fail = defaultdict(list)
examples = {}
for n in range(3, 97):
    for a, b, mult in affine_classes(n):
        cols, why = test(n, a, b)
        key = "planted" if cols else "residual"
        stats[key + " classes"] += 1
        stats[key + " rooted triples"] += mult
        if not cols:
            fail[n].append((a, b, why))
        elif n in (7, 8, 31) and n not in examples:
            examples[n] = (a, b, cols)
print("range of generated subgroup orders: 3..96")
print(dict(stats))
print("failure reason encoding: ((plane prelabelling exists, connected), number of root-pair choices)")
for n, rows in fail.items():
    print("residual", n, "classes", len(rows), "representatives", rows[:8])
print("sample verified columns", examples)
```
