```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial, prod
import numpy as np

def span(cols):
    out = [0]
    for c in cols:
        out += [x ^ c for x in out]
    return out

# L[i] represents e_i + e_9 in the deleted module (letters numbered 0..9).
# In these coordinates the symplectic pairs occupy consecutive bits.
L = tuple(((1 << (i & ~1)) - 1) ^ (1 << i) for i in range(8)) + (255, 0)
domain = span(L[:8])
assert len(set(domain)) == 256

def B(x, y):
    dual = ((x & 85) << 1) | ((x & 170) >> 1)
    return (dual & y).bit_count() & 1

assert all(B(L[i], L[j]) == (i != j) for i in range(9) for j in range(9))

def letter_map(p):
    images = [L[p[i]] ^ L[p[9]] for i in range(10)]
    g = np.empty(256, dtype=np.uint8)
    g[domain] = span(images[:8])
    assert g[list(L)].tolist() == images
    return g

def parts(n, bound=10):
    if n == 0:
        yield ()
    for k in range(min(n, bound), 0, -1):
        for rest in parts(n-k, k):
            yield (k,) + rest

def representative(lam):
    p, start = [], 0
    for k in lam:
        p.extend(range(start+1, start+k))
        p.append(start)
        start += k
    return p

def cycle_type(p):
    seen, lengths = set(), []
    for i in range(10):
        if i not in seen:
            j, k = i, 0
            while j not in seen:
                seen.add(j)
                k += 1
                j = p[j]
            lengths.append(k)
    return tuple(sorted(lengths, reverse=True))

# Each coset is represented by the image of the 45 pair vectors.
# Their symplectic nonorthogonality graph is the line graph of K_10.
# Its 10 maximum cliques are the letter stars, so the set stabilizer
# induces only S_10; its pointwise stabilizer is trivial since it spans.
pairs = list(combinations(range(10), 2))
def edge_key(t):
    return bytes(sorted(t[i] ^ t[j] for i, j in pairs))

v = L[0] ^ L[1] ^ L[2] ^ L[3]
gens = [letter_map([1, 0, *range(2, 10)]).tolist(),
        letter_map([*range(1, 10), 0]).tolist(),
        [x ^ (v if B(x, v) else 0) for x in range(256)]]
G = 2**16 * prod(2**(2*i) - 1 for i in range(1, 5))
H = factorial(10)

labels, keys = [L], [edge_key(L)]
seen = set(keys)
for t in labels:
    for g in gens:
        u = tuple(g[x] for x in t)
        key = edge_key(u)
        if key not in seen:
            seen.add(key)
            keys.append(key)
            labels.append(u)
assert len(keys) == G // H == 13056
edges = np.frombuffer(b"".join(keys), dtype=np.uint8).reshape(-1, 45)

types = list(parts(10))
z = {lam: prod(k**m * factorial(m) for k, m in Counter(lam).items())
     for lam in types}
fusion, centralizer, fix = {}, {}, {}
for lam in types:
    g = letter_map(representative(lam))
    fixed = np.flatnonzero(np.all(np.sort(g[edges], axis=1) == edges, axis=1))
    fix[lam] = len(fixed)
    counts = Counter()
    gt = g.tolist()
    for idx in fixed:
        t = labels[idx]
        lookup = {x: i for i, x in enumerate(t)}
        u = tuple(gt[x] for x in t)
        # t[9] = u[9] = 0. Translation by t[p[9]] recovers the
        # induced letter permutation of the conjugate in this stabilizer.
        matches = [tuple(lookup[x ^ s] for x in u)
                   for s in t if all((x ^ s) in lookup for x in u)]
        assert len(matches) == 1
        counts[cycle_type(matches[0])] += 1
    assert lam in counts
    fusion[lam] = frozenset(counts)
    # Number of fixed cosets giving H-type mu is |C_G(g)| / z[mu].
    orders = {n * z[mu] for mu, n in counts.items()}
    assert len(orders) == 1
    centralizer[lam] = orders.pop()

hit = set(fusion.values())
assert len(types) == 42 and sum(map(len, hit)) == 42
assert all(fusion[mu] == fusion[lam] and centralizer[mu] == centralizer[lam]
           for lam in types for mu in fusion[lam])

hit_size = 0
print("Fused S10 cycle types | fixed cosets | Sp8(2) centralizer")
for block in sorted(hit, key=min):
    lam = min(block)
    c = centralizer[lam]
    assert G % c == 0
    hit_size += G // c
    print(" = ".join(".".join(map(str, mu)) for mu in sorted(block)),
          "|", fix[lam], "|", c)

D = G - hit_size
delta = Fraction(D, G)
# Independent accounting: each nonderangement counts once when its
# incidences with fixed cosets are each weighted by 1/fix(g).
assert 1 - delta == sum(Fraction(1, z[lam] * fix[lam]) for lam in types)
print("G, degree, hit classes, hit elements:", G, len(keys), len(hit), hit_size)
print("D, delta, 325D-89|G|:", D, delta, 325*D-89*G)
```
