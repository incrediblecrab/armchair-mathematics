```python
from itertools import combinations, product

def certify(m, heights):
    n = 4*m
    packets = [(a, h) for (a, b), pair in zip(product(range(2), repeat=2), heights)
               for h in pair]
    blocks = []
    for c, (h, t) in enumerate(heights):
        a, b = divmod(c, 2)
        r = (m - 1 + a)//2
        splits = [2]*r
        if (a, b) == (1, 1):
            splits[:2] = [1, 3]
        assert sum(splits) == 2*r <= m
        for s in splits:
            v = s*h + (4-s)*t
            assert v % 4 == 0
            blocks.append((v//4 % m, 2*c, s))
    assert len(blocks) == 2*m-2
    assert len({v for v, _, _ in blocks}) >= 3

    # Bit y of row k means k blocks have divided height sum y modulo m.
    mask = (1 << m) - 1
    rows = [1] + [0]*m
    history = [rows]
    for v, _, _ in blocks:
        rows = [rows[0]] + [
            old | (((prev << v) | (prev >> (m-v))) & mask)
            for old, prev in zip(rows[1:], rows[:-1])]
        history.append(rows)
    assert rows[m] & 1
    k, y = m, 0
    counts = [0]*8
    for i in reversed(range(len(blocks))):
        if (history[i][k] >> y) & 1:
            continue
        v, c, s = blocks[i]
        counts[c] += s
        counts[c+1] += 4-s
        k, y = k-1, (y-v) % m
    assert (k, y) == (0, 0)
    assert sum(counts) == n and all(0 <= c <= m for c in counts)
    p = next(i for i, c in enumerate(counts) if 0 < c < m)

    # Realize the exact missing horizontal residue in one partial packet.
    indices = [list(range(c)) for c in counts]
    x = sum(a+4*j for (a, h), js in zip(packets, indices) for j in js)
    assert x % 4 == 0
    delta = (-x//4) % m
    for i in reversed(range(counts[p])):
        step = min(delta, m-counts[p])
        indices[p][i] += step
        delta -= step
    assert delta == 0 and all(0 <= j < m for js in indices for j in js)
    S = [(a+4*j, h % n) for (a, h), js in zip(packets, indices) for j in js]
    sums = tuple(map(sum, zip(*S)))
    assert len(set(S)) == n and all(z % n == 0 for z in sums)
    return counts, sums

bases = extensions = 0
for m in range(5, 26):
    n = 4*m
    divs = [d for d in range(1, n+1) if n % d == 0]
    pairs = [list(combinations([d for d in divs if d % 4 == b], 2))
             for a, b in product(range(2), repeat=2)]
    num = 0
    for heights in product(*pairs):
        counts, sums = certify(m, heights)
        num += 1
    if num:
        print("n =", n, "bases with verified point witnesses =", num,
              "extensions covered =", 2*len(divs)*num)
    bases += num
    extensions += 2*len(divs)*num
print("total bases =", bases, "total extensions =", extensions)
```
