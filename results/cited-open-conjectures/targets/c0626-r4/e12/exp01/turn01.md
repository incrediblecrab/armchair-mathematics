```python
from itertools import combinations, permutations
from collections import Counter
from functools import reduce
from operator import xor, or_

# Translate so the five divided pair sums have XOR zero.
# Their three missing points then form the nonzero part of a plane.
def sums(P, k):
    return {reduce(xor, q, 0) for q in combinations(P, k)}

for P0 in combinations(range(8), 5):
    s = reduce(xor, P0)
    P = {p ^ s for p in P0}
    assert sums(P, 2) == sums(P, 3) == set(range(1, 8))
    assert sums(P, 4) == P and sums(P, 5) == {0}
    missing = set(range(8)) - P
    assert len(missing) == 3 and reduce(xor, missing) == 0

def insert(b, x):
    while x:
        i = x.bit_length() - 1
        if not b[i]:
            b[i] = x
            return
        x ^= b[i]

def remainder(b, x):
    for i in range(len(b)-1, -1, -1):
        if (x >> i) & 1:
            x ^= b[i]
    return x

def screen(r, mu, extra):
    # r marked affine-basis sites; all sites are odd masks in that basis.
    # A homomorphism F: F2^13 -> H sends the first r units to the
    # low C4-coordinate vectors of the marked basis terms. Each other
    # term is the sum of its indicated basis lifts plus 2F(extra unit).
    a = [1 << i for i in range(r) for _ in range(mu[i]-1)] + list(extra)
    assert r + len(a) == 13
    n = 1 << len(a)
    par, carry = [0]*n, [0]*n
    eq = [0]*13
    avoid_plane_zero, avoid_zero = [], []
    for x in range(1, n):
        low = x & -x
        prev = x ^ low
        t = a[low.bit_length()-1]
        p = par[x] = par[prev] ^ t
        c = carry[x] = carry[prev] ^ (par[prev] & t)
        # Exactly one choice of marked basis terms (mask p) makes
        # this an even-length row with zero sum in G/2G.
        w = x.bit_count() + p.bit_count()
        e = (x << r) | (c ^ p)
        if w in (6, 8):
            insert(eq, e)
        elif w in (2, 4, 10):
            # For 2, one pair would give a forbidden four-sum.
            # For 4 or 10, four pairs or one pair would give twelve.
            avoid_plane_zero.append(e)
        elif w == 12:
            avoid_zero.append(e)

    # The r-1 independent affine differences of parity sites cannot
    # lose more than two dimensions on projection to the long bits.
    b = [0]*13
    for i in range(1, r):
        insert(b, remainder(eq, 1 ^ (1 << i)))
    rank = sum(bool(v) for v in b)
    if rank < r-3:
        return "long-rank"
    if any(remainder(eq, e) == 0 for e in avoid_plane_zero):
        return "forced-2/4/10"
    if any(remainder(eq, e) == 0 for e in avoid_zero):
        return "forced-12"
    return "survives-linear"

def profiles(r, prefix=(), cap=7, budget=3):
    if len(prefix) == r:
        if sum(prefix) <= 13:
            yield prefix
        return
    for m in range(1, min(cap, 2*budget+1)+1):
        yield from profiles(r, prefix+(m,), m, budget-m//2)

totals = Counter()
examples = []
for r in (4, 5, 6):
    # At most three residual pairs: all sites of multiplicity >=2
    # (at most three distinct sites) extend to an affine basis.
    # At least seven distinct sites are needed, hence r >= 4.
    sites = [v for v in range(1, 1 << r) if v.bit_count() in (3, 5)]
    for mu in profiles(r):
        k = 13 - sum(mu)
        if not 0 <= k <= len(sites):
            continue
        perms = [p for p in permutations(range(r))
                 if all(mu[i] == mu[p[i]] for i in range(r))]
        maps = [tuple(1 << sum(1 << p[i] for i in range(r) if v >> i & 1)
                      for v in range(1 << r)) for p in perms]
        seen = set()
        for extra in combinations(sites, k):
            key = sum(1 << v for v in extra)
            if key in seen:
                continue
            for mp in maps:
                seen.add(reduce(or_, (mp[v] for v in extra), 0))
            result = screen(r, mu, extra)
            totals[r, sum(m//2 for m in mu), result] += 1
            if result == "survives-linear" and len(examples) < 20:
                examples.append((r, mu, extra))
        from math import comb
        assert len(seen) == comb(len(sites), k)
    print("basis size", r, sorted((key[1:], n) for key, n in totals.items()
                                  if key[0] == r), flush=True)
print("marked-basis orbit representatives", sum(totals.values()))
print("linear survivors", sum(n for key,n in totals.items() if key[-1]=="survives-linear"))
print("first survivors", examples)
```
