```python
from itertools import combinations
from collections import Counter

# Bit j is the color of position j (1 = black). The two pentagons
# have steps 1 and 2, respectively, in Petersen spoke coordinates.
def pentagons(step):
    patterns = []
    for m in range(32):
        touched = 0
        for j in range(5):
            k = (j + step) % 5
            if ((m >> j) ^ (m >> k)) & 1 == 0:
                ends = (1 << j) | (1 << k)
                if ends & touched:
                    break
                touched |= ends
        else:
            patterns.append((m, touched))
    assert len(patterns) == 10
    return patterns

states = [(o, ot, h, ht) for o, ot in pentagons(1)
          for h, ht in pentagons(2)]
def spokes(p, q, mask):
    o, ot, _, _ = states[p]
    _, _, h, ht = states[q]
    return not (mask & ~(o ^ h) & (ot | ht))

# p at i and q at i+1. Spokes 1,2 point forward; 3,4 point back.
def adjacent(p, q):
    return spokes(p, q, 0b00110) and spokes(q, p, 0b11000)

regular = [q for q in range(100) if spokes(q, q, 1)]
pred = {q: [p for p in regular if adjacent(p, q)] for q in regular}
weight = [o.bit_count() + h.bit_count() - 4 for o, _, h, _ in states]
assert set(weight) == {0, 1, 2}

# In sheet zero, fix the socket black, replace spoke 0 by its two
# edges to the socket, and count the prescribed core neighbor there.
def marked(p, core):
    o, ot, h, ht = states[p]
    return (not (o & ot & 1 or h & ht & 1)
            and (o & 1) + (h & 1) + core <= 1)

lengths = list(range(3, 32, 2))
N = max(lengths)
raw = {(n, core): 0 for n in lengths for core in (0, 1)}
for start in range(100):
    cores = [core for core in (0, 1) if marked(start, core)]
    if not cores:
        continue
    closing = [q for q in regular if adjacent(q, start)]
    # Bit z records sum(weight) = z, including the marked sheet.
    dp = {q: (1 << (weight[start] + weight[q])) if adjacent(start, q)
          else 0 for q in regular}
    for n in range(3, N + 1):
        new = {}
        for q in regular:
            bits = 0
            for p in pred[q]:
                bits |= dp[p]
            new[q] = bits << weight[q]
        dp = new
        if n % 2:
            bits = 0
            for q in closing:
                bits |= dp[q]
            for core in cores:
                raw[n, core] |= bits

S = {(n, k): {2*z - 2*n + 1 for z in range(2*n + 1)
               if (bits >> z) & 1} for (n, k), bits in raw.items()}
def describe(s):
    if not s:
        return "empty"
    if s == set(range(min(s), max(s)+1, 2)):
        return f"[{min(s)},{max(s)}]/2"
    return str(sorted(s))

print("Nearest shifts; ordinary states:", len(regular),
      "ordinary directed transitions:", sum(map(len, pred.values())))
print("n : D_arm with black socket, white core ; black core")
for n in lengths:
    print(n, describe(S[n, 0]), describe(S[n, 1]))

hist = Counter()
exceptions = []
for ns in combinations(lengths, 3):
    support = set()
    # By global complementation take the triangle majority black.
    # Its two black vertices require white sockets. The minority
    # white vertex permits either socket color.
    for i, t in enumerate(ns):
        a, b = [v for j, v in enumerate(ns) if i != j]
        major = {-x-y for x in S[a, 0] for y in S[b, 0]}
        minor = S[t, 0] | {-x for x in S[t, 1]}
        support.update(1 + u + v for u in major for v in minor)
    support |= {-x for x in support}
    best = min(map(abs, support), default=None)
    hist[best] += 1
    if best is None or best > 2:
        exceptions.append((ns, sorted(support)))
    if ns == (3, 5, 7):
        print("triangle (3,5,7) total D:", describe(support))
print("triangle triples by exact minimum |D|:", dict(hist))
print("counterexamples:", exceptions[:5])
```
