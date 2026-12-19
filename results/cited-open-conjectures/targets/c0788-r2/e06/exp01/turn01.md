```python
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod

pairs = tuple(combinations(range(8), 2))
by_weight = [tuple(p for p in pairs if sum(p) % 8 == w) for w in range(8)]
choices = [[tuple(combinations(group, d)) for d in range(len(group) + 1)]
           for group in by_weight]

total = weight_pass = 0
passing_histograms = []
for ws in combinations_with_replacement(range(8), 8):
    ds = tuple(ws.count(w) for w in range(8))
    if any(d > len(group) for d, group in zip(ds, by_weight)):
        continue
    multiplicity = prod(comb(len(group), d) for d, group in zip(ds, by_weight))
    total += multiplicity
    if not any(sum(four) % 8 == 0 for four in combinations(ws, 4)):
        passing_histograms.append(ds)
        weight_pass += multiplicity

assert total == comb(28, 8)
print("normalized sets:", total, "four-weight rejects:", total - weight_pass,
      "four-weight passes:", weight_pass, "passing histograms:", len(passing_histograms),
      flush=True)

# Lane 8*x+y holds the integer count at (x,y). No lane can overflow:
# each cardinality has at most C(17,8) subsets.
bits = 16
assert comb(17, 8) < 1 << bits
lane = (1 << bits) - 1
width = 64 * bits
mask = (1 << width) - 1
shift_args = {}
for x in range(8):
    for y in range(8):
        low = sum(lane << (bits * (8*r+c)) for r in range(8) for c in range(8-y))
        shift_args[x, y] = (low, mask ^ low, bits*y, bits*(8-y), 8*bits*x)

def points(ps):
    return [(0, 0)] + [q for u, v in ps for q in ((u, v), (v, u))]

def zero_count(ps):
    dp = [1, 1] + [0]*7  # The origin has already been inserted.
    for size, q in enumerate(points(ps)[1:], 2):
        low, high, left, right, row = shift_args[q]
        for k in range(min(8, size), 0, -1):
            a = dp[k-1]
            b = ((a & low) << left) | ((a & high) >> right)
            dp[k] += ((b << row) & mask) | (b >> (width-row))
    return dp[8] & lane

def independent_count(ps):
    dp = [{(0, 0): 1}] + [{} for _ in range(8)]
    for size, (x, y) in enumerate(points(ps), 1):
        for k in range(min(size, 8), 0, -1):
            for (a, b), count in dp[k-1].items():
                q = ((a+x) % 8, (b+y) % 8)
                dp[k][q] = dp[k].get(q, 0) + count
    return dp[8].get((0, 0), 0)

tested = survivors = 0
minimum = maximum = example = None
for ds in passing_histograms:
    for groups in product(*(choices[w][d] for w, d in enumerate(ds))):
        ps = tuple(p for group in groups for p in group)
        count = zero_count(ps)
        tested += 1
        if minimum is None or count < minimum:
            minimum, example = count, ps
        maximum = count if maximum is None else max(maximum, count)
        if count == 0:
            check = independent_count(ps)
            assert check == 0
            survivors += 1
            print("COUNTEREXAMPLE: origin plus both orientations of", ps,
                  "independent integer count:", check, flush=True)

assert tested == weight_pass
print("full DP tested:", tested, "zero-free survivors:", survivors)
if example is not None:
    brute = sum(sum(x for x, y in subset) % 8 == 0 and
                sum(y for x, y in subset) % 8 == 0
                for subset in combinations(points(example), 8))
    assert brute == minimum == independent_count(example)
    print("among four-weight passes: min:", minimum, "max:", maximum,
          "minimizing pairs:", example, "direct enumeration:", brute)
```
