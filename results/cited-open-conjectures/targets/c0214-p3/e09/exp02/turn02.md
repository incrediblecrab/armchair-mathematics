```python
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, gcd

alphas = ((6, 4, 1), (7, 5, 2))
betas = [p for r in (3, 4) for p in combinations(range(8, 0, -1), r)
         if all(x - y >= 2 for x, y in zip(p, p[1:]))]

def diagram(p):
    return {(i, j) for i, x in enumerate(p, 1) for j in range(i, i + x)}

def endpoint(n, b):
    cells = diagram(range(n, 0, -1)) - {
        (n + 1 - j, n + 1 - i) for i, j in diagram(b)}
    p = tuple(x for i in range(1, n + 1)
              if (x := sum((i, j) in cells for j in range(i, n + 1))))
    assert diagram(p) == cells
    return p

def mask(p):
    return sum(1 << (x - 1) for x in p)

def descent_counts(n, a, ends):
    # A row word uniquely determines its extension, so no digit can carry.
    area = n * (n + 1) // 2
    bits = (n ** (area - sum(a))).bit_length()
    digit = (1 << bits) - 1
    layers = [[] for _ in range(area - sum(a) + 1)]
    for m in range(1 << n):
        p = tuple(x for x in range(n, 0, -1) if m & (1 << (x - 1)))
        if len(p) >= len(a) and all(x >= y for x, y in zip(p, a)):
            layers[sum(p) - sum(a)].append((m, p))
    wanted = {mask(p): b for b, p in ends.items()}
    result = {}
    prev = {mask(a): (1, ((-1, 1),))}
    for layer in layers[1:]:
        cur = {}
        for m, p in layer:
            last = []
            for r, x in enumerate(p):
                if r < len(a) and x == a[r]:
                    continue
                if x > 1 and r + 1 < len(p) and p[r + 1] == x - 1:
                    continue
                parent = m - (1 if x == 1 else 1 << (x - 2))
                total, terms = prev[parent]
                # Row-major labels descend precisely when the previous row
                # index exceeds the row index of the appended cell.
                late = sum(v for s, v in terms if s > r)
                last.append((r, total - late + (late << bits)))
            packed = sum(v for _, v in last)
            cur[m] = packed, last
            if m in wanted:
                hist = []
                while packed:
                    hist.append(packed & digit)
                    packed >>= bits
                result[wanted[m]] = hist
        prev = cur
    assert result.keys() == ends.keys()
    return result

def polynomial(d, hist):
    # C_j counts onto fillings: insert j-1 breaks, including every descent.
    c = [0] + [sum(v * comb(d - 1 - k, j - 1 - k)
                   for k, v in enumerate(hist[:j]))
               for j in range(1, d + 1)]
    assert c[1] == 1 and c[d] == sum(hist)
    # P = d! Omega, computed in the monomial basis by Newton-Horner.
    p = [c[d]]
    scale = 1
    for j in range(d - 1, -1, -1):
        scale *= j + 1
        p = [scale * c[j] - j * p[0],
             *(p[i - 1] - j * p[i] for i in range(1, len(p))), p[-1]]
    assert p[0] == 0 and sum(p) == scale == factorial(d)
    return Fraction(p[1], scale), p, c

records = {}
controls = {}
signs = [0, 0, 0]  # negative, zero, positive nonconstant coefficients
for n in (13, 14, 15):
    ends = {b: endpoint(n, b) for b in [(), *betas]}
    for a in ((), *alphas):
        targets = {b: p for b, p in ends.items() if not a or b != a}
        hists = descent_counts(n, a, targets)
        for b, lam in targets.items():
            s, p, c = polynomial(sum(lam) - sum(a), hists[b])
            if not a:
                controls[n, b] = s
            elif not b:
                assert controls[n, a] == s
            else:
                records[n, a, b] = s, p, c, lam
                for x in p[1:]:
                    signs[1 + (x > 0) - (x < 0)] += 1
    assert records[n, *alphas][2] == records[n, *alphas[::-1]][2]

print("Shapes:", len(records), "nonconstant coefficient signs (-,0,+):", signs)
print("Two-cut slope strictly above both controls:",
      sum(s > max(controls[n, a], controls[n, b])
          for (n, a, b), (s, *_) in records.items()))
print("Pairs with slope strictly decreasing 13 -> 14 -> 15:",
      sum(records[13, a, b][0] > records[14, a, b][0] > records[15, a, b][0]
          for a in alphas for b in betas if b != a))
best = min(v[0] for v in records.values())
keys = [k for k, v in records.items() if v[0] == best]
print("Minimizers:", keys, "slope:", best)
n, a, b = keys[0]
s, p, c, lam = records[keys[0]]
print("Controls, differences over controls, common-denominator comparison:",
      controls[n, a], controls[n, b], s-controls[n, a], s-controls[n, b],
      [v * 211735414800 for v in (s, controls[n, a], controls[n, b])])

def direct_fillings(lam, mu, t):
    pc, states = (), {(): 1}
    for i, length in enumerate(lam, 1):
        cols = tuple(range(i + (mu[i-1] if i <= len(mu) else 0), i + length))
        common = sorted(set(cols) & set(pc))
        left = [pc.index(j) for j in common]
        right = [cols.index(j) for j in common]
        projections = {}
        for row, v in states.items():
            key = tuple(row[j] for j in left)
            projections[key] = projections.get(key, 0) + v
        totals, states = {}, {}
        for row in combinations_with_replacement(range(t), len(cols)):
            key = tuple(row[j] for j in right)
            if key not in totals:
                totals[key] = sum(v for old, v in projections.items()
                                  if all(x <= y for x, y in zip(old, key)))
            states[row] = totals[key]
        pc = cols
    return sum(states.values())

values = [direct_fillings(lam, a, t) for t in range(5)]
assert values == [sum(comb(t, j)*c[j] for j in range(t + 1)) for t in range(5)]
print("Direct row-filling counts Omega(0..4):", values)

# Compact exact representation of the full C-vector when integer roots factor out.
rem = p[:]
roots = []
for k in range(len(p)):
    mult = 0
    while len(rem) > 1:
        q = [rem[-1]]
        for x in reversed(rem[1:-1]):
            q.append(x - k*q[-1])
        if rem[0] != k*q[-1]:
            break
        rem = q[::-1]
        mult += 1
    if mult:
        roots.append((k, mult))
g = gcd(*rem)
print("Omega(t) = prefactor * product (t+k)^m * residual(t)")
print("prefactor:", Fraction(g, factorial(len(c)-1)), "(k,m):", roots)
print("primitive residual ascending coefficients:", [x//g for x in rem])
```
