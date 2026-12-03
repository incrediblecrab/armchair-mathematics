```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
import numpy as np

def words(prefix, left):
    if len(prefix) == 10:
        if prefix[-1] != prefix[0]:
            yield tuple(prefix)
        return
    for i in range(5):
        if left[i] and (not prefix or prefix[-1] != i):
            left[i] -= 1
            prefix.append(i)
            yield from words(prefix, left)
            prefix.pop()
            left[i] += 1

W = np.array(list(words([], [2] * 5)), dtype=np.int8)
following = np.roll(W, -1, axis=1)
positions = W.argsort(axis=1, kind="stable")
base = np.sign(np.arange(5)[None, :] - np.arange(5)[:, None]).astype(np.int8)

def histogram(A):
    products = np.cumprod(A[W, following], axis=1, dtype=np.int8)
    closed = products[:, -1] == 1
    signs = np.ones_like(W)
    signs[:, 1:] = products[:, :-1]
    by_class = np.take_along_axis(signs, positions, axis=1)
    e = (by_class[:, ::2] == by_class[:, 1::2]).sum(axis=1)
    return tuple(map(int, np.bincount(e[closed], minlength=6)))

def cycle_count(hist, t):
    n = sum(h * t**(10-e) * (t-1)**e for e, h in enumerate(hist))
    assert n % 5 == 0
    return n // 5

h = histogram(base)
moments = [sum(h[e] * comb(e, j) for e in range(j, 6)) for j in range(6)]
assert all(x % 5 == 0 for x in moments)
print("rooted words, closed, histogram e=0..5:", len(W), sum(h), h)
print("H_j / t^(10-j), j=0..5:", [2*x for x in moments])
print("N2 coefficients, degrees 10 down to 5:",
      [(-1)**j * (x//5) for j, x in enumerate(moments)])
print("N2(t), t=1..4:", [cycle_count(h, t) for t in range(1, 5)])

# Switching the signs of individual classes normalizes a[0,j] to +1.
# Each normalized template represents exactly 16 labeled templates.
spectrum = Counter()
pairs = list(combinations(range(1, 5), 2))
for mask in range(64):
    A = base.copy()
    for b, (i, j) in enumerate(pairs):
        if mask & (1 << b):
            A[i, j] *= -1
            A[j, i] *= -1
    spectrum[histogram(A)] += 16
for hist, multiplicity in sorted(spectrum.items()):
    print("labeled templates, histogram, leading coefficient, N2(2):",
          multiplicity, hist, sum(hist)//5, cycle_count(hist, 2))

# Independent count from the graph definition: choose two vertices per
# class and count Hamilton cycles in the induced graph, fixing vertex 0.
def hamilton_count(types):
    V = [(i, s) for i, pair in enumerate(types) for s in pair]
    out = [sum(1 << v for v, (j, u) in enumerate(V)
               if i != j and s*u == int(base[i, j])) for i, s in V]
    full = (1 << 10) - 1

    @lru_cache(None)
    def paths(v, seen):
        if seen == full:
            return out[v] & 1
        todo = out[v] & ~seen
        n = 0
        while todo:
            b = todo & -todo
            todo -= b
            n += paths(b.bit_length()-1, seen | b)
        return n

    result = paths(0, 1)
    paths.cache_clear()
    return result

B = [0] * 6
for types in product(((1, 1), (1, -1), (-1, -1)), repeat=5):
    e = sum(a == b for a, b in types)
    B[e] += hamilton_count(types)
assert all(5 * B[e] == 2**e * h[e] for e in range(6))
print("induced-graph Hamilton sums by number of same-sign pairs:", B)

V = list(product(range(5), (1, -1), range(2)))
def arc(v, w):
    i, s, _ = v
    j, u, _ = w
    return i != j and s*u == int(base[i, j])

out = {v: {w for w in V if arc(v, w)} for v in V}
print("degree pairs at r=4:",
      Counter((len(out[v]), sum(v in out[w] for w in V)) for v in V))
print("opposite-sign common-outneighbor sizes:",
      {len(out[i, 1, a] & out[i, -1, b])
       for i, a, b in product(range(5), range(2), range(2))})
witness = [(i, s, 0) for s in (1, -1) for i in range(5)]
assert len(set(witness)) == 10
assert all(arc(v, w) for v, w in zip(witness, witness[1:] + witness[:1]))
print("2-balanced witness (class, sign, clone), valid even at t=1:", witness)
```
