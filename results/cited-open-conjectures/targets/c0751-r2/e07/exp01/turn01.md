```python
from itertools import combinations
from functools import cache
from collections import Counter
from math import prod

def edges(n):
    return {ij: 1 << k for k, ij in enumerate(combinations(range(n), 2))}

def direction_classes(n, E):
    triples = [E[a,b] | E[a,c] | E[b,c] for a,b,c in combinations(range(n), 3)]
    doubles = [E[i,j] | E[k,l] for (i,j),(k,l) in combinations(E, 2)
               if len({i,j,k,l}) == 4]
    return triples, doubles

def covers(mask, choices):
    by_edge = {}
    for c in choices:
        if c & mask == c:
            t = c
            while t:
                b = t & -t
                by_edge.setdefault(b, []).append(c)
                t ^= b
    def visit(m):
        if not m:
            yield ()
            return
        for c in by_edge.get(m & -m, ()):
            if c & m == c:
                for rest in visit(m ^ c):
                    yield (c,) + rest
    return visit(mask)

Q, E = edges(6), edges(8)
qt, qd = direction_classes(6, Q)
st, sd = direction_classes(8, E)
pencils = list(covers(sum(Q.values()), qt + qd))
print("Eight-label class counts (triple, double):", len(st), len(sd))
print("Six-label quotient pencils, by number of triple classes:",
      sorted(Counter(sum(c.bit_count() == 3 for c in p) for p in pencils).items()))

# If a spatial triple exists, distinguish it. Otherwise distinguish a double
# class and forbid triples throughout. Fibers are the six occupied lines.
for name, fiber, classes in [
    ("distinguished triple", (0,0,0,1,2,3,4,5), st + sd),
    ("no spatial triples", (0,0,1,1,2,3,4,5), sd),
]:
    lifts = {q: 0 for q in Q.values()}
    anchor = 0
    for (i,j), b in E.items():
        a, c = sorted((fiber[i], fiber[j]))
        if a == c:
            anchor |= b
        else:
            lifts[Q[a,c]] |= b
    assert (anchor | sum(lifts.values())) == sum(E.values())
    ways = {}
    for c in qt + qd:
        cross_edges = sum(v for b,v in lifts.items() if c & b)
        ways[c] = sum(1 for _ in covers(cross_edges, classes))
    hist = Counter()
    extensions = 0
    largest = 0
    for p in pencils:
        w = prod(ways[c] for c in p)
        if w:
            hist[sum(c.bit_count() == 3 for c in p)] += 1
            extensions += w
            largest = max(largest, w)
    print(name, "locally coverable pencils by quotient triples:", sorted(hist.items()),
          "anchored 28-pair covers with pencil:", extensions,
          "max extensions of one pencil:", largest)
```
