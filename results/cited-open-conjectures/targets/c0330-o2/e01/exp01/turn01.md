```python
from collections import Counter
from itertools import combinations, permutations
from math import comb

def edge(u, v):
    return (u, v) if u < v else (v, u)

def path_baseline(k):
    # Test every labeled graph on k+1 vertices under the missing-edge definition.
    m = k + 1
    bits = {e: 1 << i for i, e in enumerate(combinations(range(m), 2))}
    paths = {
        sum(bits[edge(u, v)] for u, v in zip(p, p[1:]))
        for p in permutations(range(m), k) if p[0] < p[-1]
    }
    contains = bytearray(any(g & p == p for p in paths)
                         for g in range(1 << len(bits)))
    sizes = Counter(
        g.bit_count() for g, present in enumerate(contains)
        if not present and all(contains[g | b] for b in bits.values() if not g & b)
    )
    return min(sizes), sizes[min(sizes)]

def witness(F, n, k):
    # Return (omitted vertex, path order); all other vertices form the center.
    for y in range(n):
        remaining = {e for e in F if y not in e}
        if len(remaining) > comb(k, 2) - (k - 1):
            continue
        active = {v for e in remaining for v in e}
        if len(active) > k:
            continue
        # Every active vertex must be on the path. Residual isolates are interchangeable.
        padding = [v for v in range(n) if v != y and v not in active][:k-len(active)]
        for p in permutations(sorted(active) + padding):
            if p[0] < p[-1] and all(edge(u, v) not in remaining for u, v in zip(p, p[1:])):
                return y, p
    return None

for k in (4, 5):
    baseline, minimizers = path_baseline(k)
    threshold = comb(k + 1, 2) - baseline
    Q = {e for e in combinations(range(k), 2) if e[1] - e[0] > 1}
    tight = len(Q) + (k - 1) + 1
    assert tight == threshold + 1
    print(f"k={k}: sat({k+1},P_{k})={baseline}, labeled minimizers={minimizers}, "
          f"missing edges required={tight}")
    for s in range(4, k + 2):
        x = k + s
        n = x + 1
        extra = sorted(set(combinations(range(x), 2)) - Q)
        generated = eligible = free = hits = 0
        successful_deletions = Counter()
        for neighbors in combinations(range(x), k - 1):
            base = Q | {(u, x) for u in neighbors}
            for f in extra:
                generated += 1
                F = base | {f}
                deg = Counter(v for e in F for v in e)
                if len(deg) != n or max(deg.values()) > k - 1:
                    continue
                eligible += 1
                if witness(F, n, k) is not None:
                    continue
                free += 1
                cert = {g: witness(F - {g}, n, k) for g in sorted(F)}
                passed = sum(w is not None for w in cert.values())
                successful_deletions[passed] += 1
                assert cert[f] is not None
                if passed == tight:
                    hits += 1
                    print("HIT:", dict(k=k, s=s, n=n, complement=sorted(F),
                                       host_edges=comb(n, 2)-len(F),
                                       conjectured=comb(s, 2)+s*(k+1)+baseline,
                                       deletion_witnesses=cert))
        print(f"  s={s}, n={n}: generated={generated}, degree-eligible={eligible}, "
              f"target-free={free}, successful-deletion histogram="
              f"{dict(sorted(successful_deletions.items()))}, saturated={hits}")
```
