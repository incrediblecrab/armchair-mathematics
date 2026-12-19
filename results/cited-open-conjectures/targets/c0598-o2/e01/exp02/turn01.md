```python
from collections import Counter

def test(m, p, f):
    # Field elements are encoded by their base-p coefficients, constant term first.
    d = len(f) - 1
    q = p**d
    assert q == m*m and f[-1] == 1
    F = range(q)
    digits = [tuple(z // p**i % p for i in range(d)) for z in F]

    def encode(v):
        return sum((c % p) * p**i for i, c in enumerate(v))

    def product(x, y):
        v = [0] * (2*d - 1)
        for i, a in enumerate(digits[x]):
            for j, b in enumerate(digits[y]):
                v[i+j] += a*b
        for k in range(2*d-2, d-1, -1):
            for i in range(d):
                v[k-d+i] -= v[k] * f[i]
        return encode(v[:d])

    add = [[encode(a+b for a, b in zip(x, y)) for y in digits] for x in digits]
    sub = [[encode(a-b for a, b in zip(x, y)) for y in digits] for x in digits]
    mul = [[product(x, y) for y in F] for x in F]
    assert all(len(set(row)) == q for row in mul[1:])

    def power(x, n):
        y = 1
        for _ in range(n):
            y = mul[y][x]
        return y

    S = [x for x in F if power(x, m) == x]
    rooms = sorted({tuple(sorted(add[a][s] for s in S)) for a in F})
    assert len(rooms) == len(S) == m and sorted(sum(rooms, ())) == list(F)
    room = {a: i for i, T in enumerate(rooms) for a in T}

    def adjacent(x, y):
        a, b = x
        u, v = y
        return x != y and (room[a] == room[u] or add[b][v] == mul[a][u])

    # Distinct robber/cop incidence lines agree where delta_a*u = delta_b.
    # Enumerate every nonzero difference pair, including parallel lines.
    overlap = Counter()
    for da in F:
        for db in F:
            if da or db:
                for T in rooms:
                    overlap[sum(mul[da][u] == db for u in T)] += 1
    assert max(overlap) == 1

    # Assign the two endpoints singly and each inter-room bridge as a pair.
    A = [T[0] for T in rooms for _ in range(2)]
    path = []
    for width in [1] + [2]*(m-1) + [1]:
        i = len(path)
        for b in F:
            trial = [(A[i], b)]
            if width == 2:
                trial.append((A[i+1], sub[mul[A[i]][A[i+1]]][b]))
            P = path + trial
            if len(set(P)) == len(P) and all(
                adjacent(P[h], P[j]) == (j == h+1)
                for j in range(i, len(P)) for h in range(j)
            ):
                path = P
                break
        else:
            raise AssertionError(("no path extension", m, i))
    assert len(path) == 2*m
    edges = [(i, j) for j in range(len(path)) for i in range(j)
             if adjacent(path[i], path[j])]
    assert edges == [(i, i+1) for i in range(2*m-1)]

    print(f"m={m} n={q*q} max_line_overlap={max(overlap)} "
          f"certified_c={m} certified_L={len(path)} first_free_k={len(path)+1} "
          f"L-c={len(path)-m}")
    print("  path:", path)

    if m == 5:
        # Independently check the evasion certificate against the actual closed
        # neighborhoods, even when the chosen empty room is the robber's own.
        V = [(a, b) for a in F for b in F]
        N = [sum(1 << j for j, y in enumerate(V) if x == y or adjacent(x, y))
             for x in V]
        all_vertices = (1 << len(V)) - 1
        dominated = 0
        for T in rooms:
            dominated |= N[T[0]*q]
        assert dominated == all_vertices
        seen = frontier = 1
        while frontier:
            nxt = 0
            while frontier:
                bit = frontier & -frontier
                frontier ^= bit
                nxt |= N[bit.bit_length()-1]
            frontier = nxt & ~seen
            seen |= frontier
        assert seen == all_vertices
        hits = Counter()
        for t, T in enumerate(rooms):
            mask = sum(1 << (u*q+v) for u in T for v in F)
            outside = [i for i, (a, b) in enumerate(V) if room[a] != t]
            assert all((N[c] & mask).bit_count() == m for c in outside)
            for r, (a, b) in enumerate(V):
                dest = sum(1 << (u*q + sub[mul[a][u]][b]) for u in T)
                assert dest.bit_count() == m and not (dest & ~N[r])
                for c in outside:
                    if c != r:
                        hits[(dest & N[c]).bit_count()] += 1
        assert max(hits) == 1
        print("  connected vertices:", seen.bit_count(),
              "edges:", sum(n.bit_count()-1 for n in N)//2,
              "dominated by one cop per room:", dominated.bit_count())
        print("  (robber, target room, distinct outside cop) triples by "
              "number of controlled destinations:", dict(sorted(hits.items())))

for params in [(5, 5, (-2, 0, 1)), (7, 7, (-3, 0, 1)),
               (8, 2, (1, 1, 0, 0, 0, 0, 1)), (9, 3, (2, 1, 0, 0, 1))]:
    test(*params)
```
