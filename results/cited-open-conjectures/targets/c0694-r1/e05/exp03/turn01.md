```python
from collections import Counter
from itertools import combinations, permutations
from sympy import Matrix, Rational

# Impose just one output symmetry beta, not AGL(4,2) or any slot reordering.
# beta is also an input codeword h: 0^1^2^3 = 0 and its weight is even.
h = tuple(x ^ 1 if x < 8 else x for x in range(16))
T = list(combinations(range(16), 2))
ht = lambda t: tuple(sorted(h[x] for x in t))
fixed = [t for t in T if ht(t) == t]
print("transposition orbits under h:", {1: len(fixed), 2: (len(T)-len(fixed))//2})

# Fix the first four image pairs to their respective input pairs.
# Every lift y in this section satisfies h y beta = y, in paper product order.
# Thus t y and (h t h) y are either both centers or neither; only fixed t
# can cover y uniquely. All fixed t stay in this section.
words = [p for p in permutations(range(8, 16))
         if all(p[i] < p[i+1] for i in range(0, 8, 2))]
edges = list(combinations(range(8, 16), 2))
edge_id = {e:i for i,e in enumerate(edges)}
fibers = Counter(p[:2] for p in words)
assert len(words) == 2520 and set(fibers.values()) == {90}

def syndrome(mask):
    s = 0
    for i in range(8):
        if mask >> i & 1:
            s ^= i
    return s

for parity in (0, 1):
    assert Counter(syndrome(m) for m in range(256) if m.bit_count()%2 == parity) == dict.fromkeys(range(8), 16)

Q = [None] * len(edges)
offsets = Counter()
for p in words:
    y = tuple(range(8)) + p
    row = Counter()
    external = set()
    for a,b in fixed:
        z = list(y)
        z[a],z[b] = z[b],z[a]
        mask = sum((z[2*i] > z[2*i+1]) << i for i in range(8))
        uz = tuple(sorted(z[2*i:2*i+2]) for i in range(8))
        e = tuple(uz[4])
        row[edge_id[e]] += 1
        if a//2 != b//2:
            external.add(tuple(map(tuple, uz)))
            offsets[syndrome(mask)] += 1
    assert len(external) == 24 and sum(row.values()) == 32
    k = edge_id[p[:2]]
    r = tuple(row[j] for j in range(len(edges)))
    if Q[k] is None:
        Q[k] = r
    assert Q[k] == r

# Sum the exact tag equations over the 8 odd syndromes. An active word
# contributes 8 internally; each active external neighbor contributes 1,
# regardless of its tag, because adding its offset permutes the syndromes.
# Sum again over words having a given fifth pair. Its fiber has 90 words.
Q = Matrix(Q)
rhs = Matrix([8*fibers[e] for e in edges])
assert Q == Q.T
sol = Q.inv() * rhs
print("fixed-section words, fiber sizes:", len(words), Counter(fibers.values()))
print("sorted-lift external syndrome offsets:", sorted(offsets.items()))
print("quotient row entries:", sorted(Counter(Q.row(0)).items()))
print("exact eigenvalues:", Q.eigenvals())
print("required active-word counts per fiber:", Counter(sol))
assert set(sol) == {Rational(45, 2)}
```
