```python
from collections import Counter, deque
from functools import cache, lru_cache
from itertools import permutations, product

def diagnose(m):
    items = "abcdefg"[:m]
    bit = {x: 1 << j for j, x in enumerate(items)}
    full = (1 << m) - 1
    perms = list(map("".join, permutations(items)))
    def project(r, keep):
        return "".join(x for x in r if x in keep)

    first = [r for r in perms if project(r, "abcd") == "dbac"
             and project(r, items[4:]) == items[4:]]
    second = [r for r in perms if project(r, "abcd") == "bcda"]

    @cache
    def options(r):
        return (r,) + tuple(r[:j] + r[j+1] + r[j] + r[j+2:] for j in range(m-1))

    def picks(a, b):
        result = []
        for j in range(m):
            x = (b if j % 2 else a)[0]
            result.append(x)
            a, b = a.replace(x, ""), b.replace(x, "")
        return "".join(result)

    @lru_cache(maxsize=131072)
    def bundle2(a, b):
        return sum(bit[x] for x in picks(a, b)[1::2])

    @cache
    def values(r, h):
        w = {r[-1]: 0}
        for x, y in reversed(list(zip(r, r[1:]))):
            w[x] = w[y] + (h if x in items[4:] else 1)
        return tuple(sum(w[x] for x in items if mask & bit[x]) for mask in range(full+1))

    def scores(s, i, v):
        a, b = s
        return ([v[full ^ bundle2(x, b)] for x in options(a)] if i == 0 else
                [v[bundle2(a, x)] for x in options(b)])

    @cache
    def ordinal_vector(r, mask):
        return tuple(j for j, x in enumerate(r) if bit[x] & mask)

    counts = Counter()
    shortest = None
    for truth in product(first, second):
        for hs in product((1, 4), repeat=2):
            v = [values(r, h) for r, h in zip(truth, hs)]
            queue = deque([truth])
            parent = {truth: None}
            while queue:
                s = queue.popleft()
                a, b = s
                p = project(b, "bcd")
                assert b.index("b") < b.index("c")
                z = [scores(s, i, v[i]) for i in range(2)]
                if "bc" not in b:
                    counts[p, "not adjacent"] += 1
                else:
                    k = b.index("b") + 1
                    old, new = bundle2(a, b), bundle2(a, options(b)[k])
                    delta = z[1][k] - z[1][0]
                    if old == new:
                        kind = "same bundle"
                    elif all(x <= y for x, y in zip(ordinal_vector(truth[1], old),
                                                     ordinal_vector(truth[1], new))):
                        assert delta < 0
                        kind = "old bundle ordinally dominates new"
                    elif delta > 0:
                        assert z[1][k] < max(z[1])
                        kind = "profitable but not best"
                    else:
                        kind = "incomparable bundles: " + ("tied" if delta == 0 else "loss")
                    counts[p, kind] += 1

                    if p == "dbc":
                        path = [s]
                        while parent[path[-1]] is not None:
                            path.append(parent[path[-1]])
                        if shortest is None or len(path) < len(shortest[0]):
                            shortest = (path[::-1], hs)

                for i in range(2):
                    best = max(z[i])
                    if best <= z[i][0]:
                        continue
                    for r, pay in zip(options(s[i]), z[i]):
                        if pay == best:
                            t = (a, r) if i else (r, b)
                            if t not in parent:
                                parent[t] = s
                                queue.append(t)

    assert sum(counts.values()) == {6: 5327, 7: 90497}[m]
    print("m =", m, "agent 2's b,c crossing at all reachable instance/profile occurrences:")
    for key, n in sorted(counts.items()):
        print(key, n)
    if shortest:
        path, hs = shortest
        v = [values(r, h) for r, h in zip(path[0], hs)]
        print("Shortest prefix to dbc with bc adjacent; H =", hs)
        for s, t in zip(path, path[1:]):
            i, = [j for j in (0, 1) if s[j] != t[j]]
            k = options(s[i]).index(t[i])
            z = scores(s, i, v[i])
            assert z[k] == max(z) and z[k] > z[0]
            print(s, "picks", picks(*s), "agent", i+1, "swap", k, "[stay, swaps]", z)
        a, b = path[-1]
        k = b.index("b") + 1
        print(path[-1], "picks", picks(a, b), "attempted dbc->dcb swap", k,
              "resulting picks", picks(a, options(b)[k]), "agent 2 [stay, swaps]",
              scores(path[-1], 1, v[1]))
    print(flush=True)

for m in (6, 7):
    diagnose(m)
```
