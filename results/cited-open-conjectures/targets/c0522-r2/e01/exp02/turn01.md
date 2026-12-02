```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb, factorial, prod

def test(k, h):
    n = 4*k
    full = (1 << n) - 1
    bits = [1 << v for v in range(n)]
    groups = [sum(bits[4*i+g] for i in range(k)) for g in range(4)]
    restricted = {(0, 2), (1, 3)}
    if h == 2:
        restricted |= {(0, 3), (1, 2)}

    def edge_type(u, v):
        i, a = divmod(u, 4)
        j, b = divmod(v, 4)
        pair = tuple(sorted((a, b)))
        if a == b:
            return "internal"
        if pair in {(0, 1), (2, 3)}:
            return None
        if pair in restricted:
            return None if i == j else "restricted/different"
        return "unrestricted/" + ("same" if i == j else "different")

    adj = [0]*n
    edge_counts = Counter()
    for u in range(n):
        for v in range(u+1, n):
            t = edge_type(u, v)
            if t:
                adj[u] |= bits[v]
                adj[v] |= bits[u]
                edge_counts[t] += 1

    def pack(cols):
        return sum(c << (4*i) for i, c in enumerate(cols))

    @lru_cache(maxsize=120000)
    def key(s):
        return tuple(sorted((s >> (4*i)) & 15 for i in range(k)))

    @lru_cache(None)
    def pm(cols):
        s = pack(cols)
        if all((s & g).bit_count() % 2 == 0 for g in groups):
            return True  # Pair internally in each clique; includes the empty set.
        a = s & -s
        choices = s & adj[a.bit_length()-1]
        while choices:
            b = choices & -choices
            choices ^= b
            if pm(key(s ^ a ^ b)):
                return True
        return False

    pop = [i.bit_count() for i in range(16)]
    fac = [factorial(i) for i in range(k+1)]
    status = Counter()
    forced = Counter()
    first_forced = {}
    bad_example = {}
    orbits = 0

    for cols in combinations_with_replacement(range(16), k):
        if sum(pop[c] for c in cols) != 2*k:
            continue
        orbits += 1
        weight = fac[k] // prod(fac[f] for f in Counter(cols).values())
        p = pm(cols)
        q = pm(tuple(15-c for c in reversed(cols)))
        status[int(p), int(q)] += weight
        if not p:
            bad_example.setdefault(int(q), cols)
        if not (p and q):
            continue

        s = pack(cols)
        vertices = s
        while vertices:
            a = vertices & -vertices
            vertices ^= a
            u = a.bit_length()-1
            choices = s & adj[u]
            only = 0
            while choices:
                b = choices & -choices
                choices ^= b
                if pm(key(s ^ a ^ b)):
                    if only:
                        only = 0
                        break
                    only = b
            if only > a:  # Both endpoints detect a forced edge; count it once.
                v = only.bit_length()-1
                t = edge_type(u, v)
                forced[t] += weight
                first_forced.setdefault(t, (u, v, cols))

    assert sum(status.values()) == comb(n, 2*k)
    assert status[0, 1] == status[1, 0]
    # Simultaneous index permutations and group permutations preserving the two
    # pairings act transitively within each listed edge type.
    assert all(forced[t] % m == 0 for t, m in edge_counts.items())
    by_type = {t: (m, forced[t]//m) for t, m in sorted(edge_counts.items())}
    print(f"k={k} h={h} delta={min(x.bit_count() for x in adj)} "
          f"column_orbits={orbits} status(p(S),p(Sc))={dict(sorted(status.items()))} "
          f"B={int(status[0,1]>0)} C={int(all(forced[t]>0 for t in edge_counts))}",
          flush=True)
    print("  type: (edges, labeled witnesses per edge):", by_type,
          "\n  first forced (u,v,sorted column masks):", first_forced,
          "\n  first nonmatchable S by p(Sc):", bad_example, flush=True)
    pm.cache_clear()
    key.cache_clear()

for k in (3, 5, 7):
    for h in (1, 2):
        test(k, h)
```
