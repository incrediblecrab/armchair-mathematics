```python
from functools import cache
from itertools import product

def edge(u, v):
    return min(u, v), max(u, v)

def independence(E, n):
    adj = [0] * n
    for u, v in E:
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    @cache
    def solve(S):
        if not S:
            return 0, 1, 0  # size, number of maximizers, one maximizing mask
        b = S & -S
        R = S ^ b
        a, c, m = solve(R)
        d, f, h = solve(R & ~adj[b.bit_length() - 1])
        d, h = d + 1, h | b
        if a == d:
            return a, c + f, min(m, h)
        return (a, c, m) if a > d else (d, f, h)

    a, count, mask = solve((1 << n) - 1)
    assert mask.bit_count() == a
    assert all(not ((mask >> u) & (mask >> v) & 1) for u, v in E)
    solve.cache_clear()
    return a, count, mask

full_windows = [
    "".join(w) for w in product("OJ", repeat=5)
    if all(not (w[i] == w[i+1] == "O") for i in range(4))
    and all(not (w[i] == w[i+2] == "J") for i in range(3))
]
print("Legal fully occupied five-position windows in an intact ring:", full_windows)

for L in (12, 16):
    O = lambda i: 2 * (i % L)
    J = lambda i: 2 * (i % L) + 1
    orbits = {
        "O0-O1": [edge(O(i), O(i+1)) for i in range(L)],
        "O0-J0": [edge(O(i), J(i)) for i in range(L)],
        "J0-J2": [edge(J(i), J(i+2)) for i in range(L)],
    }
    E = set().union(*orbits.values())
    assert len(E) == 3 * L
    a, count, _ = independence(E, 2 * L)
    print(f"\nL={L}: intact alpha={a}, maximum sets={count}")
    assert 8 * a == 3 * (2 * L)

    rows = []
    for tile in ("OJO-", "JJO-"):
        for shift in range(4):
            row = {(O(i) if s == "O" else J(i)) for i in range(L)
                   if (s := tile[(i - shift) % 4]) != "-"}
            assert len(row) == a and all(not {u, v} <= row for u, v in E)
            rows.append(row)
    assert all(sum(v in row for row in rows) == 3 for v in range(2 * L))
    print("Intact eight-row certificate: all vertex counts exactly 3.")

    surviving = []
    for name, orbit in orbits.items():
        d, c, m = independence(E - {orbit[0]}, 2 * L)
        word = "".join("-OJ*"[(m >> (2*i)) & 3] for i in range(L))
        print(f"delete {name}: orbit={len(orbit)}, alpha={d}, "
              f"maximum sets={c}, witness={word} (* means both)")
        if d == a:
            surviving.append(name)
    print("Tight one-deletion branches requiring further search:", surviving)
```
