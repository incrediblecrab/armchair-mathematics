```python
from collections import Counter
from math import comb

def words(k):
    n = 1 << k
    def visit(w, tail, used):
        if len(w) == n + k - 1:
            if tail == 0:
                yield w
            return
        for bit in (0, 1):
            e = 2 * tail + bit
            if not (used >> e) & 1:
                yield from visit(w + str(bit), e % (n // 2), used | (1 << e))
    yield from visit("0" * k, 0, 1)

def formal_layers(w, D):
    # A monomial records multiplicities of nonsingleton interval types (length, ones).
    # All singleton weights are the same; their number is m minus the recorded lengths.
    # Four bits per multiplicity suffice through layer 10. The common sign is (-1)^d.
    assert D < 16
    tag = {}
    for t in range(2, D + 2):
        for b in range(t + 1):
            tag[t, b] = 1 << (4 * len(tag))
    dp = [[{0: 1}] + [{} for _ in range(D)]]
    for i in range(1, len(w) + 1):
        row = [a.copy() for a in dp[-1]]
        ones = int(w[i-1])
        for t in range(2, min(i, D + 1) + 1):
            ones += int(w[i-t])
            shift = tag[t, ones]
            for d in range(t-1, min(i-1, D) + 1):
                dest = row[d]
                for mon, count in dp[i-t][d-(t-1)].items():
                    key = mon + shift
                    dest[key] = dest.get(key, 0) + count
        dp.append(row)
    for d, counts in enumerate(dp[-1]):
        assert sum(counts.values()) == comb(len(w)-1, d)
    return dp[-1]

examples = {
    4: (8, "0000101100111101000", "0000101111001101000"),
    5: (10, "000001101000100111011111001010110000",
            "000001101010011111011100100010110000"),
}

for k in (4, 5):
    classes = [Counter() for _ in range(k+1)]
    for w in words(k):
        for d, counts in enumerate(formal_layers(w, k)):
            classes[d][tuple(sorted(counts.items()))] += 1
    print("k =", k, "exact formal (classes, tied pairs) by degree:",
          [(len(c), sum(comb(s, 2) for s in c.values())) for c in classes],
          flush=True)
    D, u, v = examples[k]
    A, B = formal_layers(u, D), formal_layers(v, D)
    print("deep pair: numbers of differing monomial counts by degree:",
          [sum(a.get(x, 0) != b.get(x, 0) for x in a.keys() | b.keys())
           for a, b in zip(A, B)], flush=True)
```
