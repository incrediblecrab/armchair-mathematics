```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb

# Divide out q for each extended arm: its two adjacent vertices have
# total color at least 1. Compute normalized coefficients through degree b+4.
# Pack coefficients in 256-bit digits. Even without properness, a coefficient
# on <=151 vertices at original weight <=82 is <= C(232,82) < 2^256.
BITS = 256
DIGIT = (1 << BITS) - 1
assert comb(232, 82) <= DIGIT

def pack(coeffs):
    return sum(v << (BITS * j) for j, v in enumerate(coeffs))

def coeff(x, j):
    return (x >> (BITS * j)) & DIGIT

def valuation(x):
    return ((x & -x).bit_length() - 1) // BITS

@cache
def branch(s, a, D):
    M = 1 << (BITS * (D + 1))
    fixed = []
    for h in range(D + 1):
        # A plain tip may have any color other than its hub's color h.
        plain = pack(int(w != h) for w in range(D + 1))
        # At normalized weight w, the tip t and extra leaf have sum w+1.
        extended = pack(
            sum(t != h and t != w + 1 - t for t in range(w + 2))
            for w in range(D + 1)
        )
        f = pow(plain, s - a, M) * pow(extended, a, M)
        fixed.append((f << (BITS * h)) % M)
    total = sum(fixed)
    return tuple((total - f) % M for f in fixed)

def stable_prefix(s, A):
    D = len(A) + 4
    mask = (1 << (BITS * (D + 1))) - 1
    messages = [branch(s, a, D) for a in A]
    ans = 0
    for c in range(D + 1):
        term = 1 << (BITS * c)
        for msg in messages:
            term = (term * msg[c]) & mask
            if not term:
                break
        ans += term
    return ans & mask

seed = [(0, 4, 7, 11), (1, 2, 9, 10)]
seed_values = [stable_prefix(11, A) for A in seed]
print("seed (four edges at one hub, [q^26], [q^27]):",
      [(sum(comb(a, 4) for a in A), coeff(x, 4), coeff(x, 5))
       for A, x in zip(seed, seed_values)])
assert [coeff(x, 5) for x in seed_values] == [2238, 1586]

totals = Counter()
diff_offset = Counter()
diff_from_leading = Counter()
earliest = latest = longest = None
ties = []
print("b s | all_tuples multi_buckets tuples_in_multi pairs unresolved")
for b in range(4, 7):
    for s in range(4, 13):
        buckets = defaultdict(list)
        for A in combinations_with_replacement(range(s + 1), b):
            key = (sum(A), sum(a*a for a in A), sum(a**3 for a in A))
            buckets[key].append(A)
        row = Counter(all_tuples=sum(map(len, buckets.values())))
        assert row["all_tuples"] == comb(s + b, b)
        for (m, _, _), group in buckets.items():
            if len(group) < 2:
                continue
            row["multi_buckets"] += 1
            row["tuples_in_multi"] += len(group)
            n = 1 + b * (1 + s) + m
            vals = [(A, stable_prefix(s, A)) for A in group]
            for (A, x), (B, y) in combinations(vals, 2):
                row["pairs"] += 1
                if x == y:
                    row["unresolved"] += 1
                    if len(ties) < 8:
                        ties.append((b, s, A, B))
                    continue
                j = valuation(x ^ y)
                w = m + j
                gap = j - min(valuation(x), valuation(y))
                diff_offset[j - b] += 1
                diff_from_leading[gap] += 1
                rec = (w, n, b, s, A, B, coeff(x, j), coeff(y, j))
                if earliest is None or w < earliest[0]:
                    earliest = rec
                if latest is None or w > latest[0]:
                    latest = rec
                if longest is None or gap > longest[0]:
                    longest = (gap, rec)
        totals.update(row)
        print(b, s, "|", *(row[k] for k in
              ("all_tuples", "multi_buckets", "tuples_in_multi", "pairs", "unresolved")))
print("totals:", dict(totals))
print("first mismatch minus (sum(a)+b):", sorted(diff_offset.items()))
print("first mismatch minus smaller leading weight:", sorted(diff_from_leading.items()))
print("extreme certificates (weight,n,b,s,A,B,coeff_A,coeff_B):", earliest, latest)
print("largest gap and certificate:", longest)
print("unresolved examples:", ties)
```
