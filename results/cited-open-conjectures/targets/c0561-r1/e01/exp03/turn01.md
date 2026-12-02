```python
from itertools import combinations_with_replacement, permutations, product
from math import comb, prod

def search(m, expected):
    n = 3*m
    D = list(combinations_with_replacement(range(m+1), 3))
    ds = range(m, (n-2)//2 + 1)
    orbit = {v: i for i, a in enumerate(D) for v in set(permutations(a))}
    weight = [len(set(permutations(a))) * prod(comb(m, x) for x in a) for a in D]
    assert sum(weight) == 2**n

    # In lexicographic order, a later triple cannot be below an earlier one.
    later = [sum(1 << j for j in range(i+1, len(D))
                 if not all(x <= y for x, y in zip(a, D[j])))
             for i, a in enumerate(D)]

    # Each bit represents one (s,t), with s sorted but t ordered.
    # Within-block symmetry makes realizing t equivalent to realizing
    # every particular trace on S with those three counts.
    coverage = [0]*len(D)
    tests = {d: [] for d in ds}
    offset = 0
    for d in ds:
        for s in (a for a in D if sum(a) == d+1):
            ts = list(product(*(range(x+1) for x in s)))
            mask = ((1 << len(ts))-1) << offset
            tests[d].append((s, ts, offset, mask))
            for k, t in enumerate(ts):
                bit = 1 << (offset+k)
                for v in product(*(range(y, y+m-x+1) for x, y in zip(s, t))):
                    coverage[orbit[v]] |= bit
            offset += len(ts)

    bound = {d: comb(n,d) for d in ds}
    layers = {k: sum(1 << i for i, a in enumerate(D) if sum(a) == k)
              for k in range(n+1)}
    stats = {d: dict(heavy=0, winners=0, best=-1, mixed=-1, equal=0,
                     other_equal=0, hits=[0]*len(tests[d]), certificate=None)
             for d in ds}
    count = 0

    def visit(available, selected, size, covered, ranks):
        nonlocal count
        count += 1
        for d in ds:
            z = stats[d]
            heavy = size > bound[d]
            z["heavy"] += heavy
            shattered = False
            for j, (_, _, _, mask) in enumerate(tests[d]):
                if covered & mask == mask:
                    shattered = True
                    z["hits"][j] += heavy
            if shattered:
                continue
            z["best"] = max(z["best"], size)
            if ranks.bit_count() >= 2:
                z["mixed"] = max(z["mixed"], size)
            if size == bound[d]:
                z["equal"] += 1
                z["other_equal"] += selected not in (layers[d], layers[n-d])
            if heavy:
                z["winners"] += 1
                if z["certificate"] is None or size > z["certificate"]["size"]:
                    terms = [(a, weight[i]) for i, a in enumerate(D) if selected >> i & 1]
                    missing = [(s, next(t for k, t in enumerate(ts)
                                        if not (covered >> (off+k) & 1)))
                               for s, ts, off, _ in tests[d]]
                    z["certificate"] = dict(m=m, d=d, size=size, terms=terms,
                                            missing=missing)
        while available:
            bit = available & -available
            available ^= bit
            i = bit.bit_length()-1
            visit(available & later[i], selected | bit, size + weight[i],
                  covered | coverage[i], ranks | (1 << sum(D[i])))

    visit((1 << len(D))-1, 0, 0, 0, 0)
    assert count == expected, (m, count, expected)
    print(f"m={m} n={n} profiles={count}")
    for d, z in stats.items():
        common = [s for (s, _, _, _), h in zip(tests[d], z["hits"])
                  if h == z["heavy"] and h > 0]
        print(f"  d={d} bound={bound[d]} overweight={z['heavy']} "
              f"winners={z['winners']} max_admissible={z['best']} "
              f"max_admissible_mixed_rank={z['mixed']} equality={z['equal']} "
              f"nonstandard_equality={z['other_equal']} "
              f"s_shattered_by_every_overweight_profile={common}")
        if z["certificate"] is not None:
            print("  COUNTEREXAMPLE:", z["certificate"])

for m, expected in [(4, 352), (5, 2431), (6, 21760)]:
    search(m, expected)
```
