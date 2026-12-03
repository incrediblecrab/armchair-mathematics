```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

A, B, C = range(3), range(3, 6), range(6, 9)
D = (9, 10)
T, U, W = range(11, 14), range(14, 17), range(17, 20)
P, Q = range(11), range(11, 24)
qtriples = (T, U, W)

base = set(product(P, Q)) | set(product(T, range(14, 24)))
for clique in (A, B, range(6, 11), T, U, W):
    base.update(combinations(clique, 2))

# Pattern bits: 1 deletes diagonal entries; 2 deletes off-diagonal entries.
def patterns(budget):
    return [p for p in product(range(4), repeat=3) if sum(p) <= budget]

def deletions(triple, pattern):
    return {(x, y) for block, mode in zip(qtriples, pattern)
            for i, x in enumerate(triple) for j, y in enumerate(block)
            if mode & (1 if i == j else 2)}

def mask(vertices):
    return sum(1 << v for v in vertices)

def pm_counts(adj, *sets):
    @lru_cache(None)
    def p(s):
        if not s:
            return 1
        x = s & -s
        rest = s ^ x
        choices = adj[x.bit_length() - 1] & rest
        total = 0
        while choices:
            y = choices & -choices
            choices ^= y
            total += p(rest ^ y)
        return total
    return tuple(p(s) for s in sets)

# Remove two T vertices from Q, replacing them by one P vertex.
S = mask([10, *range(13, 24)])
exterior = ((1, 11), (3, 12), (0, 2), (4, 5), (6, 7), (8, 9))
R = mask(v for edge in exterior for v in edge)
assert S ^ R == (1 << 24) - 1 and not (S & R)
assert S.bit_count() == R.bit_count() == 12

tested = admissible = rejected = 0
hist = Counter()
for a, b, c, d in product(patterns(1), patterns(1), patterns(3), range(4)):
    tested += 1
    removed = deletions(A, a) | deletions(B, b) | deletions(C, c)
    if d:
        removed.update(product(D, qtriples[d - 1]))
    edges = base - removed
    adj = [0] * 24
    for x, y in edges:
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    if min(n.bit_count() for n in adj) < 14:
        continue
    admissible += 1
    ps, pr = pm_counts(adj, S, R)
    hist[ps, pr] += 1
    rejected += (ps == 0) != (pr == 0)
    assert all(e in edges for e in exterior)

print("raw masks:", tested, "degree-admissible:", admissible)
print("(p(S), p(exterior)) -> admissible masks:", sorted(hist.items()))
print("rejected by this one partition:", rejected)
if rejected == admissible:
    print("closure-passing masks: none; forced-edge tests needed: 0")
print("S:", [v for v in range(24) if S >> v & 1])
print("exterior six-matching:", exterior)
print("Tutte barrier in S: {10,13}; remaining component orders: 3,3,1,1,1,1")
```
