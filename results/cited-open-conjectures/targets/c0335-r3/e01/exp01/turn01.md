```python
from fractions import Fraction
from itertools import combinations_with_replacement as multisets

types = ["0", "1"]
for _ in range(3):
    types = ["".join(pair) for pair in multisets(types, 2)]
groups = [[] for _ in range(25)]
for triple in multisets(types, 3):
    mask = "".join(triple)
    groups[mask.count("1")].append(mask)
counts = list(map(len, groups))
assert (sum(counts), counts[9], counts[17]) == (1771, 135, 70)
print("Rooted mask counts, k=0..24:", counts)

def canonical(mask):
    words = list(mask)
    for _ in range(3):
        words = ["".join(sorted(words[i:i+2])) for i in range(0, len(words), 2)]
    return "".join(sorted(words))

def parents(mask):
    # Breadth-first numbering: root 0, depth-four leaves 22..45.
    p = [-1, 0, 0, 0] + [v for v in range(1, 22) for _ in range(2)]
    return p + [v for v, bit in enumerate(mask, 22) if bit == "1" for _ in range(2)]

def distance_product(p, x):
    s = x.copy()
    for v in range(len(p)-1, 0, -1):
        s[p[v]] += s[v]
    # Each edge contributes its subtree mass to the root's weighted distance sum.
    y = [sum(s[1:])]
    for v in range(1, len(p)):
        y.append(y[p[v]] + s[0] - 2*s[v])
    return y

def bounds(mask, j):
    p = parents(mask)
    x = [1] * len(p)
    for _ in range(j):
        x = distance_product(p, x)
    y = distance_product(p, x)
    ratios = [Fraction(a, b) for a, b in zip(y, x)]
    return min(ratios), max(ratios)

def microinterval(lo, hi):
    # Endpoints are integers in units of 10^-6, rounded outward.
    return (lo.numerator * 10**6 // lo.denominator,
            -((-hi.numerator * 10**6) // hi.denominator))

J = 24
gaps = []
totals = [0, 0, 0]
separators = {}
for k in [9, 17] + [i for i in range(25) if i not in (9, 17)]:
    prefix = "1"*k + "0"*(24-k)
    c = canonical(prefix)
    assert c in groups[k]
    lc, uc = bounds(prefix, J)
    assert (lc, uc) == bounds(c, J)
    others = [(m, *bounds(m, J)) for m in groups[k] if m != c]
    if not others:
        continue
    higher = sum(lo > uc for _, lo, hi in others)
    lower = sum(hi < lc for _, lo, hi in others)
    unresolved = len(others) - higher - lower
    for i, count in enumerate((higher, lower, unresolved)):
        totals[i] += count
    m, lo, hi = min(others, key=lambda row: row[2])
    minlo = min(row[1] for row in others)
    gaps.append((minlo - uc, hi - lc, k, m))
    if higher == len(others):
        a = (uc.numerator * 10**6) // uc.denominator + 1
        if Fraction(a, 10**6) < minlo:
            separators[k] = a
    if k in (9, 17):
        print("Spill k, higher/lower/unresolved:", k, higher, lower, unresolved,
              "C interval:", microinterval(lc, uc),
              "best rival interval:", microinterval(minlo, hi),
              "gap interval:", microinterval(minlo-uc, hi-lc),
              "mask attaining best upper bound:", m)
    if lower:
        print("COUNTEREXAMPLE: k, mask left-to-right, j, U_T, L_C:",
              k, m, J, hi, lc)
    if unresolved:
        print("Overlapping masks at k =", k,
              [m for m, lo, hi in others if lo <= uc and hi >= lc])

print("All noncomparator masks: higher/lower/unresolved =", totals, "j =", J)
print("Strict separators q=a/10^6, as k:a, with U_C < q < every rival L_T:",
      dict(sorted(separators.items())))
glo = min(row[0] for row in gaps)
_, ghi, k, mask = min(gaps, key=lambda row: row[1])
print("Global minimum rival-minus-complete gap in units of 10^-6:",
      microinterval(glo, ghi), "best upper bound at k, mask:", k, mask)
```
