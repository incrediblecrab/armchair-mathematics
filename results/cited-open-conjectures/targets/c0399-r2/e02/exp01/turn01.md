```python
from collections import Counter
from fractions import Fraction as F

base = (2, -7, 11, 19, -31, -5, 13, -23, 37, 43)
# Row-major, top-left black. Gamma crosses rows; Delta stays in a row.
halves = [tuple(k for k in range(10) if sum(divmod(k, 5)) % 2 == p)
          for p in (0, 1)]
order = (halves[0] + halves[1]) * 9
horizontal = [tuple(j for j in (k-1, k+1) if j // 5 == k // 5)
              for k in range(10)]

def partition(axis):
    initial = tuple((1, 0) if k == axis else (0, b) for k, b in enumerate(base))
    parts = [(F(-128), F(128), initial, "")]
    for k in order:
        new = []
        for lo, hi, state, word in parts:
            g = state[(k + 5) % 10]
            d = tuple(sum(state[j][i] for j in horizontal[k]) for i in (0, 1))
            a, b = g[0] - d[0], g[1] - d[1]
            root = F(-b, a) if a else None
            cuts = [lo, root, hi] if root is not None and lo < root < hi else [lo, hi]
            for l, r in zip(cuts, cuts[1:]):
                diff = a * ((l + r) / 2) + b
                winner = g if diff >= 0 else d
                y = (winner[0] - state[k][0], winner[1] - state[k][1])
                sign = "R" if diff > 0 else "B" if diff < 0 else "="
                new.append((l, r, state[:k] + (y,) + state[k+1:], word + sign))
        parts = new
    assert all(state == initial for _, _, state, _ in parts)
    assert parts[0][0] == -128 and parts[-1][1] == 128
    assert all(x[1] == y[0] for x, y in zip(parts, parts[1:]))
    return parts

def replay(axis, z):
    # Positive denominator scaling gives an integer certificate at rational z.
    x = [b * z.denominator for b in base]
    x[axis] = z.numerator
    initial = tuple(x)
    diffs = []
    for _ in range(9):
        for half in halves:
            old = x.copy()
            for k in half:
                r, c = divmod(k, 5)
                g = old[5 * (1-r) + c]
                d = (old[k-1] if c else 0) + (old[k+1] if c < 4 else 0)
                diffs.append(g - d)
                x[k] = max(g, d) - old[k]
    assert len(diffs) == 90 and tuple(x) == initial
    word = "".join("R" if v > 0 else "B" if v < 0 else "=" for v in diffs)
    if "=" not in word and word.count("R") != 30:
        print("COUNTEREXAMPLE", "axis", axis+1, "parameter", z,
              "integer labeling", initial, "order (1-based)", [k+1 for k in order[:10]],
              "red", word.count("R"), "90 differences", diffs, "return", tuple(x))
        raise SystemExit
    return word

totals, flips = Counter(), Counter()
discarded = internal = 0
example = None
for axis in range(10):
    parts = partition(axis)
    hist = Counter()
    for lo, hi, _, symbolic in parts:
        word = replay(axis, (lo + hi) / 2)
        assert word == symbolic
        if "=" not in word:
            hist[word.count("R")] += 1
    for left, right in zip(parts, parts[1:]):
        z = left[1]
        assert "=" in replay(axis, z)
        internal += 1
        u, v = left[3], right[3]
        if "=" in u or "=" in v:
            continue
        gains = [i+1 for i, (a, b) in enumerate(zip(u, v)) if a == "B" and b == "R"]
        losses = [i+1 for i, (a, b) in enumerate(zip(u, v)) if a == "R" and b == "B"]
        flips[len(gains), len(losses)] += 1
        size = len(gains) + len(losses)
        if example is None or size > example[0]:
            example = (size, axis+1, z, (left[0]+z)/2, (z+right[1])/2, gains, losses)
    endpoint_counts = []
    for z in (F(-128), F(128)):
        w = replay(axis, z)
        endpoint_counts.append("tie" if "=" in w else w.count("R"))
    tied = len(parts) - sum(hist.values())
    discarded += tied
    totals.update(hist)
    print("axis", axis+1, "intervals", len(parts), "tied intervals", tied,
          "generic red histogram", dict(hist), "endpoint results", endpoint_counts)

print("All axes: generic interval red histogram", dict(totals),
      "tied intervals", discarded, "internal breakpoints checked", internal)
print("Adjacent generic intervals: (red gains, red losses) -> crossings", dict(sorted(flips.items())))
print("Largest crossing: (number flipped, axis, wall, left sample, right sample,",
      "red gain positions, red loss positions), positions 1-based:", example)
```
