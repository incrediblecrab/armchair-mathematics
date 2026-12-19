```python
from collections import Counter
from itertools import accumulate, combinations, product
from math import isqrt
from sympy import primerange

def sign_changes(word):
    nz = [v for v in accumulate(word) if v]
    return sum(a*b < 0 for a, b in zip(nz, nz[1:]))

counts = Counter(sign_changes(w) for w in product((-1, 1), repeat=4))
print("four-sign words by number of prefix-sum sign changes:", dict(sorted(counts.items())))
assert max(counts) == 1

def transfer(m):
    return ([{0: 1, 1: 1}]
            + [{i-1: 1, i: 2, i+1: 1} for i in range(1, m)]
            + [{m-1: 2, m: 2}])

def audit_minors(T):
    m = len(T)-1
    adjacent_principal = set()
    least_move = None
    tested = 0
    for i, j in combinations(range(m+1), 2):
        r, s = T[i], T[j]
        def det(k, l):
            return r.get(k, 0)*s.get(l, 0) - r.get(l, 0)*s.get(k, 0)
        # Any minor using a column outside this union is zero.
        for k, l in combinations(sorted(r.keys() | s.keys()), 2):
            assert det(k, l) >= 0
            tested += 1
        assert det(i, j) > 0
        if j == i+1:
            adjacent_principal.add(det(i, j))
        # Arrive at (i,j) by advancing one of two distinct indices.
        for k, l in ((i-1, j), (i, j-1)):
            if 0 <= k < l:
                value = det(k, l)
                assert value > 0
                least_move = value if least_move is None else min(least_move, value)
    return tested, sorted(adjacent_principal), least_move

def folded_edges(s, L):
    m = L//2
    c = [0]*L
    b, r = 1, (-s) % L
    for k in range(2*s+1):
        c[r] += b
        b = -b * (2*s-k) // (k+1)
        r = (r+1) % L
    B = [(-v if (s+a) & 1 else v) for a, v in enumerate(c[:m+1])]
    return [B[a]-B[a+1] for a in range(m)] + [2*B[m]]

for lower in (8192, 100000):
    p = next(p for p in primerange(lower+1, lower+1000) if p % 30 == 1)
    n, h = p+3, (p+3)//2
    L = ((isqrt(4*n-1)+1) | 1) if lower == 8192 else ((isqrt(16*n)-1) | 1)
    m = L//2
    assert 4*n <= L*L <= 16*n and h-1 >= 2*m-2
    T = transfer(m)
    tested, principal, move = audit_minors(T)
    u, v = folded_edges(h-1, L), folded_edges(h, L)
    assert v == [sum(b*u[k] for k, b in row.items()) for row in T]
    assert min(u) > 0 and min(v) > 0
    strict = sum(u[i]*v[i+1] > u[i+1]*v[i] for i in range(m))
    assert strict == m
    print("p,L,m", (p,L,m), "transfer minors checked", tested,
          "adjacent principal minors", principal, "least advancing minor", move,
          "strict edge-ratio comparisons", strict,
          "four-sets excluded by one-sign-change test", m*(m-1)*(m-2)*(m-3)//24,
          flush=True)
```
