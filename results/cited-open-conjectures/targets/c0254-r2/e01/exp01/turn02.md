```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import comb, prod

# Turn 1's exact base census: black-port rows at loads 0 and 1,
# number of distinct rooted branches, and one representative.
census = [
    ((), (1,), 1, 7, "Es\\o/0-1"),
    ((-1,), (1,), 11, 7, "E{Sw/0-3"),
    ((-1, 1), (), 4, 9, "G{O_ww/0-1"),
    ((-1, 1), (-1,), 2, 11, "IsP@PGXD_/0-1"),
    ((-1, 1), (-1, 1), 17, 11, "IsX@?oU@o/0-1"),
    ((-1, 1), (1,), 44, 9, "GsXPGs/0-1"),
    ((1,), (), 4, 5, "C~/0-1"),
    ((1,), (-1, 1), 5, 11, "IsX@?oU@o/0-3"),
    ((1,), (1,), 17, 7, "E{Sw/0-1"),
]
base = Counter({(a, b): k for a, b, k, _, _ in census})
base_rep = {(a, b): (n, name) for a, b, _, n, name in census}

@cache
def join(children):
    # Directly enumerate which single child, if any, matches a black parent.
    rows = [set(), set()]
    for matching in range(-1, len(children)):
        totals = {1}
        for i, (zero, one) in enumerate(children):
            ds = zero if i == matching else {-d for d in zero + one}
            totals = {s + d for s in totals for d in ds}
        rows[int(matching >= 0)].update(totals)
    return tuple(tuple(sorted(row)) for row in rows)

pool, rep = base, base_rep
for depth in range(3):
    tables = sorted(pool)
    all_hist, distinct_hist = Counter(), Counter()
    failures = []
    for triple in combinations_with_replacement(tables, 3):
        mult = Counter(triple)
        ways = prod(comb(pool[t] + r - 1, r) for t, r in mult.items())
        distinct = prod(comb(pool[t], r) for t, r in mult.items())
        zero, one = join(triple)
        ds = set(zero + one)
        spectrum = tuple(sorted(ds | {-d for d in ds}))
        m = min(map(abs, spectrum))
        all_hist[m] += ways
        distinct_hist[m] += distinct
        if m:
            failures.append(([(t, r, pool[t], rep[t]) for t, r in mult.items()],
                             spectrum, ways, distinct))
    n = sum(pool.values())
    assert sum(all_hist.values()) == comb(n + 2, 3)
    assert sum(distinct_hist.values()) == comb(n, 3)
    print("depth, rooted branches, full tables:", depth, n, len(tables))
    print("unordered branch triples by min |D|:", sorted(all_hist.items()))
    print("three pairwise nonisomorphic rooted branches:", sorted(distinct_hist.items()))
    for records, spectrum, ways, distinct in failures:
        print("non-bisection: (table, uses, available branches, representative):",
              records, "full D:", spectrum, "triples:", ways, "pairwise distinct:", distinct)
    if depth < 2:
        # Count each rooted construction once: either a base, or a root
        # with an unordered pair of branches of depth at most `depth`.
        # In a composite the two root edges are bridges; in a base neither is.
        nxt, nr = base.copy(), base_rep.copy()
        for a, b in combinations_with_replacement(tables, 2):
            t = join((a, b))
            nxt[t] += comb(pool[a] + 1, 2) if a == b else pool[a] * pool[b]
            na, xa = rep[a]
            nb, xb = rep[b]
            witness = (na + nb + 1, f"({xa},{xb})")
            if t not in nr or witness < nr[t]:
                nr[t] = witness
        assert sum(nxt.values()) == sum(base.values()) + comb(n + 1, 2)
        pool, rep = nxt, nr
```
