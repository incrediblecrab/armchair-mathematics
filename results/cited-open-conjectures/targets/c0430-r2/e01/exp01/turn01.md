```python
from itertools import combinations

def check(t):
    n = 6*t
    # A[i] = u_i for even i, v_i for odd i; B[i] is its spoke partner.
    neighbors = []
    aug = []
    for i in range(n):
        d = 1 if i % 2 else t
        js = (i, (i-d) % n, (i+d) % n)
        neighbors.append(js)
        aug.append(sum(1 << j for j in js) | (1 << (n+i)))

    for j in range(n):
        bit = 1 << j
        pivot = next((i for i in range(j, n) if aug[i] & bit), None)
        if pivot is None:
            raise ArithmeticError(f"singular M at t={t}, column={j}")
        aug[j], aug[pivot] = aug[pivot], aug[j]
        r = aug[j]
        for i in range(n):
            if i != j and aug[i] & bit:
                aug[i] ^= r

    mask = (1 << n) - 1
    assert all(r & mask == 1 << i for i, r in enumerate(aug))
    inv = [r >> n for r in aug]
    for i, (a, b, c) in enumerate(neighbors):
        assert inv[a] ^ inv[b] ^ inv[c] == 1 << i
    cols = [sum(((r >> j) & 1) << i for i, r in enumerate(inv))
            for j in range(n)]

    print(f"t={t} rank={n}")
    for j in (0, 1):
        col = cols[j]
        zero_blocks = []
        for parity in (0, 1):
            zero_blocks.append(sum(
                not any((col >> i) & 1 for i in range(s, n, t) if i % 2 == parity)
                for s in range(t)))
        print("column", ("v0", "u1")[j], "weight", col.bit_count(),
              "zero triples by A-index parity", zero_blocks)

    stats = {}
    witness = None
    checked = hits = 0
    for h, k in combinations(range(n), 2):
        missing = n - (cols[h] | cols[k]).bit_count()
        kind = "".join(sorted("u" if i % 2 else "v" for i in (h, k)))
        best, count, pair = stats.get(kind, (n+1, 0, None))
        if missing < best:
            stats[kind] = (missing, 1, (h, k))
        elif missing == best:
            stats[kind] = (best, count+1, pair)
        checked += 1
        if missing == 0:
            hits += 1
            if witness is None:
                witness = (h, k)
    assert checked == n*(n-1)//2
    print("pairs", checked, "covering", hits,
          "by type (min missed, multiplicity, example indices)", stats)

    if witness is not None:
        h, k = witness
        u, v = [0]*n, [0]*n
        for i in range(n):
            color = ((cols[h] >> i) & 1) + 2*((cols[k] >> i) & 1)
            assert color in (1, 2, 3)
            (u if i % 2 == 0 else v)[i] = color
        for i in (h, k):
            (v if i % 2 == 0 else u)[i] = 1

        # Independently check the indexed labels against the graph definition.
        empty = 0
        for i in range(n):
            if u[i] == 0:
                assert {u[(i-1) % n], v[i], u[(i+1) % n]} == {1, 2, 3}
                empty += 1
            if v[i] == 0:
                assert {v[(i-t) % n], u[i], v[(i+t) % n]} == {1, 2, 3}
                empty += 1
        weight = sum(x != 0 for x in u+v)
        assert weight == n+2 and empty == n-2
        print("CERTIFICATE", t, witness, "weight", weight, "empty checked", empty)
        print("u[0..6t-1] =", "".join(map(str, u)))
        print("v[0..6t-1] =", "".join(map(str, v)))

for t in (57, 63, 69):
    check(t)
```
