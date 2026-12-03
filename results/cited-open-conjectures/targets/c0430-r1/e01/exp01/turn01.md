```python
from collections import Counter
from itertools import combinations

for t in (3, 9, 15):
    n = 6*t
    full = (1 << n) - 1
    # Row i is u_i for even i, v_i for odd i. Column i is its spoke mate.
    H = []
    for i in range(n):
        step = t if i % 2 else 1
        H.append(sum(1 << j for j in (i, (i-step) % n, (i+step) % n)))

    aug = [row | (1 << (n+i)) for i, row in enumerate(H)]
    for j in range(n):
        k = next(k for k in range(j, n) if (aug[k] >> j) & 1)
        aug[j], aug[k] = aug[k], aug[j]
        for i in range(n):
            if i != j and (aug[i] >> j) & 1:
                aug[i] ^= aug[j]
    assert all((row & full) == 1 << i for i, row in enumerate(aug))
    cols = [sum(((row >> (n+j)) & 1) << i for i, row in enumerate(aug))
            for j in range(n)]
    for j, col in enumerate(cols):
        assert all((row & col).bit_count() % 2 == (i == j)
                   for i, row in enumerate(H))

    print(f"t={t}, GF(2) rank={n}")
    for p in (0, 1):
        print(f"inverse column {p}, B indices increasing in blocks of {t}:",
              " ".join("".join(str((cols[p] >> i) & 1)
                               for i in range(a, a+t)) for a in range(0, n, t)))

    seen = set()
    hist = {}
    hits = 0
    for p, q in combinations(range(n), 2):
        if (p, q) in seen:
            continue
        orbit = {tuple(sorted(((p+s) % n, (q+s) % n))) for s in range(0, n, 2)}
        assert not (orbit & seen)
        seen.update(orbit)
        missing = n - (cols[p] | cols[q]).bit_count()
        kind = "".join(sorted("v" if i % 2 else "u" for i in (p, q)))
        hist.setdefault(kind, Counter())[missing] += 1
        if missing:
            continue

        hits += 1
        u, v = [0]*n, [0]*n
        for i in range(n):
            color = ((cols[p] >> i) & 1) + 2*((cols[q] >> i) & 1)
            assert color in (1, 2, 3)
            (u if i % 2 else v)[i] = color
        for i in (p, q):
            (v if i % 2 else u)[i] = 1

        checked = 0
        for i in range(n):
            if u[i] == 0:
                assert {u[(i-1) % n], v[i], u[(i+1) % n]} == {1, 2, 3}
                checked += 1
            if v[i] == 0:
                assert {v[(i-t) % n], u[i], v[(i+t) % n]} == {1, 2, 3}
                checked += 1
        weight = sum(x != 0 for x in u+v)
        assert weight == n+2 and checked == n-2
        print("COUNTEREXAMPLE:", t, "holes", p, q, "weight", weight,
              "verified zero neighborhoods", checked)
        print("u[0:6t] =", "".join(map(str, u)))
        print("v[0:6t] =", "".join(map(str, v)))

    assert len(seen) == n*(n-1)//2
    print("orbit histograms {number of common zeros: number of orbits}:",
          {kind: dict(sorted(h.items())) for kind, h in sorted(hist.items())})
    print("orbits", sum(h.total() for h in hist.values()),
          "unordered pairs represented", len(seen), "covering orbits", hits)
```
