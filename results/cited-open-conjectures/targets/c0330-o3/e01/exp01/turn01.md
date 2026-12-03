```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import comb

def make_oracle(n):
    pairs = list(combinations(range(n), 2))
    bit = {e: 1 << i for i, e in enumerate(pairs)}
    paths = []
    for vertices in combinations(range(n), 4):
        orders = (p for p in permutations(vertices) if p[0] < p[-1])
        masks = [sum(bit[tuple(sorted(e))] for e in zip(p, p[1:])) for p in orders]
        paths.append((vertices, masks))

    @lru_cache(None)
    def L(F):  # F is the mask of MISSING edges
        full = (1 << n) - 1
        adj = [full ^ (1 << i) for i in range(n)]
        for (u, v), b in bit.items():
            if F & b:
                adj[u] ^= 1 << v
                adj[v] ^= 1 << u

        @lru_cache(None)
        def omega(X):
            if not X:
                return 0
            b = X & -X
            rest = X ^ b
            return max(omega(rest), 1 + omega(rest & adj[b.bit_length() - 1]))

        best = -1
        for (a, b, c, d), masks in paths:
            common = adj[a] & adj[b] & adj[c] & adj[d]
            if common.bit_count() > best and any(not (F & h) for h in masks):
                best = max(best, omega(common))
        return best
    return bit, L

bit, L = make_oracle(5)
p4 = min(10 - F.bit_count() for F in range(1 << 10)
         if L(F) < 0 and all(L(F ^ b) >= 0 for b in bit.values() if F & b))
print("sat(5,P4) by exhaustive search:", p4)
assert p4 == 4

for s in (4, 5):
    n = s + 5
    bit, L = make_oracle(n)
    C = range(s)
    P = range(s, s + 4)
    z = n - 1
    chords = {(u, v) for u, v in combinations(P, 2) if v > u + 1}
    chord_mask = sum(bit[e] for e in chords)
    target = set(combinations(range(z), 2)) - chords
    rhs = comb(s, 2) + 5*s + p4
    needed = comb(n, 2) - rhs + 1
    assert needed == 7 == 1 + len(chords) + 3

    # Seven forces ALL three chords missing and exactly three nonneighbors of z.
    hosts = set()
    roles = Counter()
    for e in sorted(target):
        role = sum(v in C for v in e)
        for T in combinations(range(z), 3):
            missing = chords | {e} | {(v, z) for v in T}
            deg = Counter(v for edge in missing for v in edge)
            if any(not 1 <= deg[v] <= 3 for v in range(n)):
                continue
            roles[role] += 1
            hosts.add(sum(bit[f] for f in missing))

    hist = Counter()
    for F in hosts:
        post = [L(F ^ b) for b in bit.values() if F & b]
        hist[L(F), min(post), sum(x >= s for x in post)] += 1
        if L(F) < s <= min(post):
            print("COUNTEREXAMPLE:", s, n, "missing", [e for e,b in bit.items() if F & b],
                  "edges", comb(n, 2) - F.bit_count(), "rhs", rhs,
                  "L before/after", L(F), post)
    print("s,n,RHS =", s, n, rhs, "anchors by #center endpoints =", dict(sorted(roles.items())),
          "distinct fixed-label hosts =", len(hosts),
          "histogram (L_before,min_L_after,#successful_additions):", dict(sorted(hist.items())))
```
