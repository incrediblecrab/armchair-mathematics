```python
from itertools import combinations

def inverse_columns(t):
    n = 6*t
    rows = []
    for i in range(n):
        d = 1 if i % 2 else t
        rows.append((1 << i) | (1 << ((i-d) % n)) | (1 << ((i+d) % n))))
    aug = [r | (1 << (n+i)) for i, r in enumerate(rows)]
    for j in range(n):
        p = next(i for i in range(j, n) if (aug[i] >> j) & 1)
        aug[j], aug[p] = aug[p], aug[j]
        for i in range(n):
            if i != j and (aug[i] >> j) & 1:
                aug[i] ^= aug[j]
    mask = (1 << n) - 1
    assert all((r & mask) == 1 << i for i, r in enumerate(aug))
    cols = [sum(((r >> (n+h)) & 1) << i for i, r in enumerate(aug))
            for h in range(n)]
    for h, col in enumerate(cols):
        assert all((r & col).bit_count() % 2 == (i == h)
                   for i, r in enumerate(rows))
    return cols

def blocks(t, col):
    # Each block is (outer mask, inner mask), bit r for index j+r*t.
    result = []
    for j in range(t):
        masks = [0, 0]
        for r in range(6):
            i = j+r*t
            masks[i % 2] |= ((col >> i) & 1) << r
        result.append(tuple(masks))
    return result

def verify_impulse(seq, h):
    t = len(seq)
    n = 6*t
    u, v = [[(seq[i % t][layer] >> (i//t)) & 1 for i in range(n)]
            for layer in (0, 1)]
    for i in range(n):
        assert not (u[i] if i % 2 else v[i])
        assert (u[(i-1) % n] ^ v[i] ^ u[(i+1) % n]) == (h == 1 and i == 1)
        assert (v[(i-t) % n] ^ u[i] ^ v[(i+t) % n]) == (h == 0 and i == 0)
    return sum(u)+sum(v)

for t in (3, 9, 15):
    cols = inverse_columns(t)
    n = 6*t
    misses = [n-(a | b).bit_count() for a, b in combinations(cols, 2)]
    print("t", t, "rank", n, "pairs", len(misses), "hits", misses.count(0),
          "min missed", min(misses), "column weights", sorted({c.bit_count() for c in cols}))
    for h in (0, 1):
        seq = blocks(t, cols[h])
        weight = verify_impulse(seq, h)
        print("source", ("v0", "u1")[h], "blocks (u,v) in hex",
              " ".join(f"{u:02x}/{v:02x}" for u, v in seq))
        # Equal pairs of outer masks at two cuts allow repeating the
        # intervening six source-free blocks without changing any equation.
        for l in range(2, t-6):
            if (seq[l-1][0], seq[l][0]) != (seq[l+5][0], seq[l+6][0]):
                continue
            segment = seq[l:l+6]
            gain = sum(u.bit_count()+v.bit_count() for u, v in segment)
            for extra in (1, 2, 8):
                extended = seq[:l] + segment*(1+extra) + seq[l+6:]
                assert verify_impulse(extended, h) == weight + extra*gain
            print("repeat indices", (l, l+5), "equal outer cut masks",
                  (seq[l-1][0], seq[l][0]), "base weight", weight, "gain", gain)
            break
```
