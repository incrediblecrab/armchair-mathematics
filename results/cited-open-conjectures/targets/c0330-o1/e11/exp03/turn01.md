```python
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial
import sympy as sp

def ak(k):
    if k <= 5:
        return k
    return (3 * 2**(k//2 - 1) if k % 2 == 0 else 2**(k//2 + 1)) - 2

def path_sat(k, m):
    if k == 4:
        return m//2 if m % 2 == 0 else (m+3)//2
    if k == 5:
        return (5*m+1)//6
    return m - m//ak(k)

def subsets(xs):
    return [frozenset(c) for h in range(len(xs)+1) for c in combinations(xs, h)]

# Centers have negative labels; path vertices are 0,...,k-1.
# Unmarked centers never affect the order event, so project them out.
def test_mark(k, m, mark, literal=False):
    marked_path = frozenset(v for v in mark if v >= 0)
    pool = set(range(m)) - marked_path
    eligible = [frozenset((i, i+1)) - marked_path for i in range(k-1)
                if marked_path <= {i, i+1}]
    q, r = len(eligible), len(pool)

    # S is the set of pool vertices before the later marked endpoint.
    # Enumerate exactly the successful S, without using the overlap formula.
    hits = {}
    for i, extras in enumerate(eligible):
        for S in subsets(extras):
            hits.setdefault(S, []).append(i)
    assert all(ids[-1]-ids[0]+1 == len(ids) for ids in hits.values())
    ways = sum(2 * factorial(len(S)+1) * factorial(r-len(S)) for S in hits)
    total = factorial(r+2)
    prob = Fraction(ways, total)
    assert prob == Fraction(q, comb(m, 2)) - Fraction(q-1, comb(m+1, 2))

    if literal:
        outsides = [pool - extras for extras in eligible]
        count = 0
        for perm in permutations((*mark, *sorted(pool))):
            pos = {v: i for i, v in enumerate(perm)}
            end = max(pos[v] for v in mark)
            count += any(all(end < pos[w] for w in outside) for outside in outsides)
        assert count == ways
        return count, total, str(prob)

# Any other missing pair has at least one endpoint outside the first
# repaired clique, and conversely. Check all endpoint-overlap patterns.
patterns = orders = collisions = 0
e = frozenset((0, 1))
for f in (frozenset((0, 2)), frozenset((2, 3))):
    for outside_e in subsets(f-e)[1:]:
        for outside_f in subsets(e-f)[1:]:
            patterns += 1
            for perm in permutations(sorted(e | f)):
                pos = {v: i for i, v in enumerate(perm)}
                orders += 1
                collisions += (max(pos[v] for v in e) < min(pos[v] for v in outside_e)
                           and max(pos[v] for v in f) < min(pos[v] for v in outside_f))
assert collisions == 0
print("distinct marks: (outside patterns, orders, collisions)", (patterns, orders, collisions))

rows = marks = 0
for k in range(4, 12):
    for m in range(max(5, ak(k)), 81):
        rows += 1
        roles = [(-2, -1)] + [(-1, v) for v in range(k)] + [(v, v+1) for v in range(k-1)]
        for mark in roles:
            marks += 1
            literal = (k, m) == (4, 5)
            result = test_mark(k, m, mark, literal)
            if literal and mark in [(-2,-1), (-1,0), (-1,1), (0,1)]:
                print("k=4 m=5: mark, successful orders, total, probability:", mark, *result)
        cap = Fraction(comb(m, 2)*(m+1), m+2*k-3)
        threshold = comb(m, 2) - path_sat(k, m) + 1
        assert cap <= comb(m-1, 2) < threshold
        if m == max(5, ak(k)):
            print("k, m, no-clique cap, strict deficit threshold:", k, m, cap, threshold)
print("parameter pairs and marked repair roles checked:", rows, marks)

# Unbounded symbolic check. For a fixed successful h-element prefix set,
# its probability on r pool vertices and two marked endpoints is W(r,h).
M, Q, K, x, y = sp.symbols("m q k x y")
def W(r, h):
    return 2*factorial(h+1) / sp.prod(r+2-j for j in range(h+2))
def target(q):
    return 2*q/(M*(M-1)) - 2*(q-1)/(M*(M+1))

# Successful prefix-set counts by size:
# center-center: (1,q+1,q); center-path: (1,q); path-path: (1).
for p, q in [(W(M,0)+(Q+1)*W(M,1)+Q*W(M,2), Q),
             (W(M-1,0)+Q*W(M-1,1), Q), (W(M-2,0), 1)]:
    assert sp.cancel(p-target(q)) == 0
cap = 1/target(K-1)
gap = (M-1)*(M-2)/2 - cap
certificate = (x+4)*(x+(x+3)*y)/(x+2*y+10)
assert sp.cancel(gap.subs({M: 5+x, K: 4+y}) - certificate) == 0
print("C(m-1,2) minus no-clique cap, x=m-5 and y=k-4:", certificate)
```
