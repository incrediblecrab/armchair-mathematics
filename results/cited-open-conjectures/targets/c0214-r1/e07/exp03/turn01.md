```python
from fractions import Fraction
from itertools import product, combinations_with_replacement
from math import comb, factorial

control = "010101"
words = sorted({"".join(b) for b in product("01", repeat=6)
                if b.count("1") == 3 and "00" in "".join(b) and "11" in "".join(b)}
               | {control})

def diagram(parts):
    return {(i, i+c) for i, length in enumerate(parts, 1) for c in range(length)}

def pf_count(bits, t):
    # The minor of these three columns counts the final 3 -> 2 -> 1 cap.
    rows = [(1, r, r*(r-1)//2) for r in range(t+2)]
    for bit in reversed(bits):
        x = y = z = 0
        for i in (range(len(rows)-1, -1, -1) if bit == "0" else range(len(rows))):
            a, b, c = rows[i]
            x += a
            y += b
            z += c
            rows[i] = x, y, z
    # Bordered 4-by-4 Pfaffian summing the ordered three-row minors.
    x = y = z = p12 = p13 = p23 = 0
    for a, b, c in rows:
        p12 += x*b - y*a
        p13 += x*c - z*a
        p23 += y*c - z*b
        x += a
        y += b
        z += c
    return p12*z - p13*y + p23*x

def direct_count(diags, t):
    # Read the inequalities from actual adjacent cells, not from the bits.
    states = {d: list(combinations_with_replacement(range(t), d)) for d in (1, 2, 3)}
    counts = dict.fromkeys(states[len(diags[0])], 1)
    for left, right in zip(diags, diags[1:]):
        le, ge = [], []
        for i, (r, c) in enumerate(left):
            for j, cell in enumerate(right):
                if cell == (r, c+1):
                    le.append((i, j))
                if cell == (r-1, c):
                    ge.append((i, j))
        counts = {v: sum(n for u, n in counts.items()
                         if all(u[i] <= v[j] for i, j in le)
                         and all(u[i] >= v[j] for i, j in ge))
                  for v in states[len(right)]}
    return sum(counts.values())

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return out

results = {}
for k in (2, 3):
    for w in words:
        bits = w*k
        N = len(bits)+3
        mu = tuple(i for i in range(len(bits), 0, -1) if bits[i-1] == "1")
        lam = (N, N-1, N-2) + mu
        cells = diagram(lam) - diagram(mu)
        m = len(cells)
        diags = [sorted(p for p in cells if p[1]-p[0] == c) for c in range(N)]
        assert m == 3*N-3 and list(map(len, diags)) == [3]*(N-2)+[2, 1]
        height = {}
        for i, j in sorted(cells):
            height[i, j] = 1 + max(height.get((i-1, j), 0), height.get((i, j-1), 0))
        h = max(height.values())

        # Reciprocity zeros at 1-h,...,0, then enough Pfaffians for degree m.
        vals = [0]*h + [pf_count(bits, t) for t in range(1, m-h+2)]
        d = differences(vals)
        omega = [sum(comb(t+h-1, r)*d[r] for r in range(min(t+h-1, m)+1))
                 for t in range(m+1)]
        assert omega[1] == 1
        assert all(omega[t] == direct_count(diags, t) for t in (2, 3, 4))
        assert all(omega[t] == pf_count(bits, t) for t in range(m-h+2, m+1))

        c = differences(omega)
        L = sum(Fraction((-1)**(r-1)*c[r], r) for r in range(1, m+1))
        # Recover every monomial coefficient with common denominator m!.
        F = factorial(m)
        nums = [0]*(m+1)
        falling = [1]
        for r, cr in enumerate(c):
            scale = cr*(F//factorial(r))
            for j, a in enumerate(falling):
                nums[j] += scale*a
            falling = [a-r*b for a, b in zip([0]+falling, falling+[0])]
        assert nums[0] == 0 and Fraction(nums[1], F) == L and sum(nums) == F
        results[w, k] = L
        bad = [(j, Fraction(a, F)) for j, a in enumerate(nums) if a < 0]
        if bad:
            print("NEGATIVE", w, k, lam, mu, bad, "Newton", c)
        print("shape", k, w, "m,h", m, h, "Omega(2,3,4)", omega[2:5],
              "L", L, "positive degrees", sum(a > 0 for a in nums))

for w in words:
    ratios = [results[w, k]/results[control, k] for k in (2, 3)]
    print("control ratio", w, *ratios,
          "fall" if ratios[1] < ratios[0] else "rise" if ratios[1] > ratios[0] else "equal")
for k in (2, 3):
    candidates = [w for w in words if w != control]
    for label, fn in (("min", min), ("max", max)):
        v = fn(results[w, k] for w in candidates)
        print(label, k, v, "ratio", v/results[control, k],
              "words", [w for w in candidates if results[w, k] == v])
```
