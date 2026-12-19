```python
from collections import Counter
from functools import cache
from itertools import permutations

def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for rest in compositions(n - i, k - 1):
                yield (i,) + rest

perms = [
    tuple(sum(((m >> i) & 1) << p[i] for i in range(4)) for m in range(16))
    for p in permutations(range(4))
]

def canonical(h):
    return min(tuple(h[m] for m in p) for p in perms)

def row_loads(h):
    return [sum(h[m] for m in range(16) if m & (1 << i)) for i in range(4)]

# Count histograms up to permutations of P, not choices of a witness
# within the same histogram. x is distinguished throughout.
root37, root55 = set(), set()
for inside in compositions(6, 4):
    for outside in compositions(11, 4):
        if not outside[0]:
            continue
        h = [0] * 16
        for j in range(4):
            h[3 + 4*j] = inside[j]
            h[4*j] = outside[j]
        if max(row_loads(h)) <= 6:
            root37.add(canonical(h))

# Fix one zero and four full columns. Enumerate the remaining twelve
# columns as a sorted list of nonzero masks, padded with zeros.
def gen55(first, left, cap, h):
    h[0] = 1 + left
    root55.add(canonical(h))
    if left:
        for m in range(first, 16):
            bits = [(m >> i) & 1 for i in range(4)]
            if all(b <= c for b, c in zip(bits, cap)):
                h[m] += 1
                gen55(m, left - 1, tuple(c-b for b, c in zip(bits, cap)), h)
                h[m] -= 1

h = [0] * 16
h[15] = 4
gen55(1, 12, (2,)*4, h)

# Exact matching counts in the largest possible G on a forced odd cut.
def cut_pm(a, b):
    sides = ((1 << a) - 1, ((1 << b) - 1) << a)
    @cache
    def p(s):
        if not s:
            return 1
        v = s & -s
        rest = s ^ v
        partners = rest & (sides[0] if v & sides[0] else sides[1])
        ans = 0
        while partners:
            w = partners & -partners
            partners ^= w
            ans += p(rest ^ w)
        return ans
    return p((1 << (a+b)) - 1)

assert cut_pm(3, 7) == cut_pm(5, 5) == 0

def test(histograms):
    stages = Counter()
    by_z = Counter()
    min_light, max_pools = 18, 0
    for h in histograms:
        z, t = h[0], h[15]
        stages["root"] += 1
        if t >= 4:
            # Even a 3+7 rectangle must use all full columns since its
            # two rows are saturated. Every zero needs >=4 full neighbors.
            assert z >= 3*t - 7 and 4*z > 3*t
            continue
        stages["fewer_than_four_full"] += 1
        cols = [m for m in range(16) for _ in range(h[m])]
        rows = Counter(frozenset(j for j, m in enumerate(cols) if m & (1 << i))
                       for i in range(4))
        pools = [(s, r) for s, r in rows.items() if len(s) == 6 and r >= 2]
        assert 1 <= len(pools) <= 2

        # For a one-bit partner the same two odd components are necessary:
        # a nonempty Tutte barrier would need a singleton third component
        # of H-degree >=8. A 5+5 cut would still need four full columns.
        # A saturated row pair must have identical neighborhoods outside x.
        # In a 3+7 root no additional pair can use an internal P column:
        # the initial two rows are saturated, and the other two cannot
        # use each other as a shared neighbor.
        light = z + sum(h[1 << i] for i in range(4))
        min_light = min(min_light, light)
        max_pools = max(max_pools, len(pools))

        def feasible(number, check_odd_cuts):
            for assignment in compositions(number, len(pools)):
                # Distinct assigned partners use distinct edges. Pool columns
                # have >=2 bits, so are never among the assigned partners.
                if any(m.bit_count() + sum(a for a, (s, _) in zip(assignment, pools)
                                          if j in s) > 7
                       for j, m in enumerate(cols)):
                    continue
                if check_odd_cuts:
                    # Three identical rows see x and all six columns.
                    # Five rows/partners assigned to one pool see any five
                    # of its columns. Either gives an unmatchable 10-set.
                    if any(r >= 3 or r + a >= 5
                           for a, (_, r) in zip(assignment, pools)):
                        continue
                return True
            return False

        if feasible(z, False):
            stages["all_zero_budgets"] += 1
            by_z[z] += 1
            if feasible(z, True):
                stages["all_zero_budgets_and_tested_odd_cuts"] += 1
                if feasible(light, True):
                    stages["all_light_budgets_and_tested_odd_cuts"] += 1
    labels = ("root", "fewer_than_four_full", "all_zero_budgets",
              "all_zero_budgets_and_tested_odd_cuts",
              "all_light_budgets_and_tested_odd_cuts")
    return ({k: stages[k] for k in labels}, dict(sorted(by_z.items())),
            (min_light, max_pools) if max_pools else None)

print("p(K3 disjoint_union K7), p(K5 disjoint_union K5):",
      cut_pm(3, 7), cut_pm(5, 5))
for name, hs in (("3+7", root37), ("5+5", root55)):
    counts, by_z, extrema = test(hs)
    print(name, counts)
    print("  simultaneous zero-budget survivors by z:", by_z)
    print("  (min zero-or-one-mask vertices, max distinct six-column pools)"
          " after full-column filter:", extrema)
```
