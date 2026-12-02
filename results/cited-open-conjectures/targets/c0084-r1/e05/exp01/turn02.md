```python
from itertools import combinations
from collections import Counter
from math import comb

def reflections(n):
    labels = [(a, a, -1) for a in range(1, n+1)]
    labels += [(a, b, s) for a, b in combinations(range(1, n+1), 2)
               for s in (1, -1)]
    return [(a, b, s, {a: s*b, -a: -s*b, b: s*a, -b: -s*a})
            for a, b, s in labels]

def rank(v, n):
    return v if v > 0 else 2*n + 1 + v

def length(p):
    n = len(p)
    return sum(v < 0 for v in p) + sum(
        (rank(a, n) > rank(b, n)) + (rank(a, n) > rank(-b, n))
        for a, b in combinations(p, 2))

def unit(n):
    T = reflections(n)
    counts = Counter()
    for k in range(2, n):
        base = frozenset(range(1, k+1))
        # w = w0 s_k. In reversed order, the excluded elements are
        # exactly W_J, whose first k letters form base. Since t=t^{-1},
        # the missing-reflection count at V is the multiplicity of V
        # among the images t(base), even for nonminimal windows.
        missing = Counter(frozenset(f.get(v, v) for v in base)
                          for _, _, _, f in T)
        for i, j in combinations(range(1, k+1), 2):
            h = tuple(sorted(base - {i, j})) + (-j, -i) + tuple(range(k+1, n+1))
            V = frozenset(h[:k])
            assert missing[V] == 1
            inv = [0]*(n+1)
            for p, v in enumerate(h, 1):
                inv[abs(v)] = p if v > 0 else -p
            pos, maximal = set(), set()
            for a, b, s, f in T:
                # th<h iff h^{-1} sends the positive root of t to a negative root.
                down = (inv[a] < 0 if a == b else
                        rank(inv[a], n) > rank(s*inv[b], n))
                if not down:
                    continue
                H = tuple(f.get(v, v) for v in h)
                A = frozenset(H[:k])
                if A == base or missing[A] != 0:
                    continue
                pos.add((a, b, s))
                if (list(H[:k]) == sorted(H[:k], key=lambda v: rank(v, n))
                        and all(v > 0 for v in H[k:])
                        and list(H[k:]) == sorted(H[k:])):
                    maximal.add((a, b, s))
                    assert length(h) - length(H) == 1
            assert pos == {(m, c, s) for m in (i, j)
                           for c in range(k+1, n+1) for s in (-1, 1)}
            assert maximal == {(j, k+1, 1)}
            counts.update(starts=1, positive_before=len(pos), positive_after=len(maximal),
                          simple=int(j == k), nonsimple_cover=int(j < k))
    assert counts["starts"] == comb(n, 3)
    assert counts["positive_before"] == 4*comb(n+1, 4)
    print("unit B", n, dict(counts), flush=True)

for n in (7, 12, 20, 30):
    unit(n)

print("balanced extreme: (m, n, top_length, missing, degree, defect)")
for m in (1, 2, 3, 4, 8, 16, 32):
    n, k = 2*m+1, m+1
    U = (1,) + tuple(range(k+1, n+1))
    u = U + tuple(v for v in range(1, n+1) if v not in U)
    V = tuple(-v for v in range(k, 0, -1))
    F = {(a, b, s) for a, b, s, f in reflections(n)
         if sum(not (1 <= f.get(v, v) <= k) for v in V) < m}
    assert F == {(a, b, -1) for a, b in combinations(range(1, k+1), 2)}
    top = length(tuple(-v for v in u))
    degree = n*n-len(F)
    assert top == n*n-m*m and degree-top == comb(m, 2)
    print((m, n, top, len(F), degree, degree-top))
```
