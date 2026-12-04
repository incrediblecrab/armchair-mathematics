```python
from collections import Counter
from itertools import combinations

def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def find_copy(adj, k):
    n = len(adj)
    eligible = sum(1 << v for v in range(n) if adj[v].bit_count() >= k + 3)

    def path(v, unused, need):
        if need == 0:
            return (v,)
        for w in vertices(adj[v] & unused):
            tail = path(w, unused ^ (1 << w), need - 1)
            if tail is not None:
                return (v,) + tail

    def centers(candidates, common, chosen):
        left = 4 - len(chosen)
        if common.bit_count() < k + left:
            return None
        if left == 0:
            for v in vertices(common):
                p = path(v, common ^ (1 << v), k - 1)
                if p is not None:
                    return chosen, p
            return None
        while candidates.bit_count() >= left:
            bit = candidates & -candidates
            candidates ^= bit
            v = bit.bit_length() - 1
            hit = centers(candidates & adj[v], common & adj[v], chosen + (v,))
            if hit is not None:
                return hit

    return centers(eligible, (1 << n) - 1, ())

def check_witness(adj, k, witness, added=None):
    c, p = witness
    assert len(c) == 4 and len(p) == k and len(set(c + p)) == k + 4
    edges = [*combinations(c, 2), *((u, v) for u in c for v in p), *zip(p, p[1:])]
    assert all(adj[u] & (1 << v) for u, v in edges)
    if added is not None:
        assert added in edges or added[::-1] in edges

def search(q, k, cap):
    full = (1 << q) - 1

    def rot(x, i):
        return ((x << i) | (x >> (q - i))) & full

    def negate(x):
        return sum(1 << ((-d) % q) for d in vertices(x))

    internal = [x for x in range(0, full + 1, 2) if negate(x) == x]
    ds = []
    for d in range(full + 1):
        orbit = {rot(d, i) for i in range(q)}
        if len(orbit) == q and d == min(orbit):
            ds.append(d)

    capped = contains = 0
    failures = Counter()
    repairs = Counter()
    best_key = best = None
    for d in ds:
        rd = negate(d)
        for a in internal:
            for b in internal:
                e = q * (a.bit_count() + b.bit_count() + 2 * d.bit_count()) // 2
                if e > cap:
                    continue
                # Shifting the origin of layer 1 accounts for q labelled D masks.
                capped += q
                adj = ([rot(a, i) | (rot(d, i) << q) for i in range(q)] +
                       [rot(rd, i) | (rot(b, i) << q) for i in range(q)])
                assert sum(row.bit_count() for row in adj) == 2 * e
                original = find_copy(adj, k)
                if original is not None:
                    check_witness(adj, k, original)
                    contains += q
                    continue

                reps = ([(0, j) for j in range(1, q // 2 + 1) if not a >> j & 1] +
                        [(q, q + j) for j in range(1, q // 2 + 1) if not b >> j & 1] +
                        [(0, q + j) for j in range(q) if not d >> j & 1])
                bad, good = [], []
                for u, v in reps:
                    assert not (adj[u] >> v & 1 or adj[v] >> u & 1)
                    adj[u] ^= 1 << v
                    adj[v] ^= 1 << u
                    hit = find_copy(adj, k)
                    if hit is None:
                        bad.append((u, v))
                    else:
                        check_witness(adj, k, hit, (u, v))
                        good.append(((u, v), hit))
                    adj[u] ^= 1 << v
                    adj[v] ^= 1 << u

                failures[len(bad)] += q
                repairs[len(good)] += q
                key = (len(bad), -len(good), e)
                if best_key is None or key < best_key:
                    best_key = key
                    best = (tuple(vertices(a)), tuple(vertices(b)), tuple(vertices(d)),
                            e, bad, good)

    assert capped == contains + sum(failures.values())
    print(f"q={q} k={k} cap={cap} raw={len(internal)**2 * (1 << q)} "
          f"aperiodic_capped={capped} contains_target={contains} "
          f"target_free={sum(failures.values())}")
    print("failed_orbits -> labelled_hosts:", sorted(failures.items()))
    print("repaired_orbits -> labelled_hosts:", sorted(repairs.items()))
    a, b, d, e, bad, good = best
    print("minimum_failed =", len(bad), "attained_by =", failures[len(bad)])
    print("minimizer: A =", a, "B =", b, "D =", d, "edges =", e)
    print("vertex labels: i in layer 0, q+i in layer 1; D = layer1 minus layer0")
    print("failed representatives:", bad)
    print("successful representatives with (centers, ordered path):", good, flush=True)

search(8, 6, 64)
search(9, 7, 74)
```
