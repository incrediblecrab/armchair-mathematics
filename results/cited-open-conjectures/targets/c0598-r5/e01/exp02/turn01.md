```python
from collections import Counter
from itertools import combinations

def remainder(f, g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length() - g.bit_length())
    return f

def first_irreducible(m):
    # A reducible degree-m polynomial has a factor of degree at most m//2.
    divisors = [g for d in range(1, m // 2 + 1)
                for g in range(1 << d, 2 << d)]
    return next(f for f in range((1 << m) + 1, 2 << m, 2)
                if all(remainder(f, g) for g in divisors))

def test(h):
    s, q = 2*h, 2*h*h
    f = first_irreducible(q.bit_length() - 1)

    def multiply(a, b):
        p = 0
        while b:
            if b & 1:
                p ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= f
        return p

    M = [[multiply(x, u) for u in range(q)] for x in range(q)]
    blocks = [range(i*s, (i+1)*s) for i in range(h)]

    def edge(p, z):
        x, y = p
        u, v = z
        return p != z and (x//s == u//s or y ^ v == M[x][u])

    # Distinct point-lines of the same slope never meet. Otherwise their
    # intersection columns satisfy d*u=e for a nonzero slope difference d.
    # Enumerate all such differences, target blocks, and attained e.
    max_hits = max(max(Counter(M[d][u] for u in B).values())
                   for d in range(1, q) for B in blocks)
    assert max_hits == 1
    safe = s - (h-1)*max_hits
    assert safe > 0

    # Build two consecutive vertices per block, checking each extension
    # against the graph predicate rather than just the incidence counts.
    path = []
    for B in blocks:
        if path:
            x, y = path[-1]
            a = next(z for u in B for z in [(u, M[x][u] ^ y)]
                     if all(not edge(p, z) for p in path[:-1]))
        else:
            a = (0, 0)
        b = next(z for v in range(q) for z in [(a[0], v)]
                 if z != a and all(not edge(p, z) for p in path))
        path.extend((a, b))
    L = len(path)
    assert L == 2*h and len(set(path)) == L
    assert all(edge(path[i], path[j]) == (j == i+1)
               for i, j in combinations(range(L), 2))

    # At small ranks, independently materialize the actual closed move
    # neighborhoods. Test every robber, every empty target block, and every
    # possible distinct single cop outside it, without symmetry reduction.
    if h in (2, 4):
        V = [(x, y) for x in range(q) for y in range(q)]
        N = [sum(1 << i for i, z in enumerate(V) if p == z or edge(p, z))
             for p in V]
        observed, checks = 0, 0
        for B in blocks:
            outside = [(i, N[i]) for i, (x, y) in enumerate(V) if x not in B]
            for r, (x, y) in enumerate(V):
                moves = sum(1 << (u*q + (M[x][u] ^ y)) for u in B)
                assert moves.bit_count() == s and moves & N[r] == moves
                for c, Nc in outside:
                    if c != r:
                        observed = max(observed, (moves & Nc).bit_count())
                        checks += 1
        assert observed == max_hits
        print(f"direct h={h}: {checks} (target,robber,cop) checks; "
              f"max excluded={observed}; edges={sum(n.bit_count()-1 for n in N)//2}")

    # h cops dominate by taking one per clique. Against h-1 cops, start using
    # any noncop seed's line into an empty block. After each cop move the
    # uncaptured robber uses its own line into an empty block, passing if needed.
    # The clique partition also caps every induced path at 2*h vertices.
    k = max(5, L+1)
    print(f"h={h} q={q} modulus={f:#x} n={q*q} "
          f"safe_line_choices>={safe} c={h} L={L} "
          f"first_admissible_k={k} c-(k-3)={h-(k-3)}")
    print("path:", path)

for h in (1, 2, 4, 8, 16):
    test(h)
```
