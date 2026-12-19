```python
from collections import Counter
from itertools import combinations

for t, modulus in [(4, 0x25), (8, 0x83), (16, 0x211)]:
    q, h = 2*t*t, 2*t

    def mul(a, b):
        z = 0
        while b:
            if b & 1:
                z ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= modulus
        return z

    M = [[mul(a, u) for u in range(q)] for a in range(q)]
    assert all(len(set(row)) == q for row in M[1:])
    cosets = [range(i*h, (i+1)*h) for i in range(t)]

    def adjacent(x, y):
        a, b = x
        u, v = y
        return x != y and (a//h == u//h or b ^ v == M[a][u])

    # For distinct slopes, intersection in a target clique is a fiber
    # of u -> (a XOR a')*u. Equal slopes and unequal intercepts are disjoint.
    max_overlap = max(max(Counter(M[d][u] for u in C).values())
                      for d in range(1, q) for C in cosets)
    assert max_overlap == 1

    if t == 4:
        # Independent check from the literal graph adjacency predicate.
        V = [(a, b) for a in range(q) for b in range(q)]
        N = [sum(1 << j for j, y in enumerate(V) if adjacent(x, y)) for x in V]
        assert all(mask.bit_count() == h*q-1+(t-1)*h for mask in N)
        hist = Counter()
        for i in range(t):
            mask = ((1 << (h*q))-1) << (i*h*q)
            outside = [N[j] & mask for j in range(len(V)) if not (mask >> j) & 1]
            assert all(s.bit_count() == h for s in outside)
            hist.update((s & z).bit_count() for s, z in combinations(outside, 2))
        assert set(hist) == {0, 1}
        print("t=4 edges:", sum(s.bit_count() for s in N)//2,
              "outside-pair intersection histogram over all target cliques:", dict(sorted(hist.items())))

    path = []
    for C in cosets:
        def points():
            return ((a, b) for a in C for b in range(q))
        entry = next(x for x in points()
                     if not path or (adjacent(path[-1], x)
                                     and not any(adjacent(v, x) for v in path[:-1])))
        second = next(x for x in points()
                      if adjacent(entry, x) and not any(adjacent(v, x) for v in path))
        path.extend([entry, second])

    assert len(set(path)) == 2*t
    assert all(adjacent(x, path[j]) == (j == i+1)
               for i, x in enumerate(path) for j in range(i+1, len(path)))

    safe_start = h*q - (t-1)*h
    safe_cross = h - (t-1)*max_overlap
    assert min(safe_start, safe_cross) > 0
    print(f"t={t} modulus={modulus:#x} order={q*q} clique_size={h*q} "
          f"safe_start_or_stay_clique>={safe_start} safe_cross_moves>={safe_cross} "
          f"c={t} p={len(path)} first_free_k={len(path)+1} slack={len(path)-2-t}")
    print("verified induced path:", path)
```
