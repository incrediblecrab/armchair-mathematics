```python
import numpy as np
from collections import Counter

N = 53
MASK = (1 << N) - 1

def sectors(q):
    # Start with 0 followed by ten ones. Each extra pair either extends
    # the current gap (11) or starts a new odd gap (01).
    a = np.array([(1 << 10) - 1], dtype=np.uint64)
    for _ in range(q):
        a = np.concatenate(((a << 2) | 1, (a << 2) | 3))
    return a

def canonical(words):
    out = np.empty_like(words)
    for lo in range(0, words.size, 16384):
        w = words[lo:lo + 16384]
        best = np.full_like(w, MASK)
        for _ in range(N):
            r = w.copy()
            for s in (1, 2, 4, 8, 16, 32):
                r ^= r >> s
            np.minimum(best, r, out=best)
            w = ((w << 1) & MASK) | (w >> (N - 1))
        out[lo:lo + best.size] = best
    return out

one = canonical(sectors(21))
small = [sectors(q) for q in range(11)]
rooted = []
for i in range(11):
    for j in range(11 - i):
        k = 10 - i - j
        lj, lk = 11 + 2*j, 11 + 2*k
        words = ((small[i][:, None, None] << (lj + lk))
                 | (small[j][None, :, None] << lk)
                 | small[k][None, None, :])
        rooted.append(words.ravel())
three, multiplicities = np.unique(canonical(np.concatenate(rooted)),
                                  return_counts=True)
assert three.size == 22528 and np.all(multiplicities == 3)
assert one.size == 2097152

ranks = np.sort(np.concatenate((one, three)))
assert np.all(ranks[1:] > ranks[:-1])  # checks uniqueness within and across types
kind = np.ones(ranks.size, dtype=np.uint8)
kind[np.searchsorted(ranks, three)] = 3
words = ranks ^ (ranks >> 1)
assert int(words[-1]) == (1 << 52) - 1

delta = words[1:] ^ words[:-1]
bad = np.flatnonzero(delta & (delta - 1))
print("one-even, three-even, total, consecutive pairs:",
      one.size, three.size, ranks.size, delta.size)
print("first and last rank:", int(ranks[0]), int(ranks[-1]))
for a, b in ((1, 1), (1, 3), (3, 1), (3, 3)):
    edges = (kind[:-1] == a) & (kind[1:] == b)
    print(f"{a}->{b}: pairs={np.count_nonzero(edges)}, "
          f"ordinary_distance_not_one={np.count_nonzero(edges[bad])}")

hist = Counter()
first = {}
for i in bad:
    x, y = int(words[i]), int(words[i+1])
    z = y
    distances = []
    for _ in range(N):
        distances.append((x ^ z).bit_count())
        z = ((z << 1) & MASK) | (z >> 52)
    h, m = distances[0], min(distances)
    assert m > 0
    hist[h, m] += 1
    key = "nonadjacent in Q53" if m > 1 else "first-occurrence failure only"
    if key not in first:
        first[key] = dict(suffix_index_zero_based=int(i),
                          ranks=(int(ranks[i]), int(ranks[i+1])),
                          words=(f"{x:053b}", f"{y:053b}"),
                          even_gaps=(int(kind[i]), int(kind[i+1])),
                          ordinary=h, minimum=m, minimizing_left_shift=distances.index(m))

print("ordinary-distance failures:", bad.size)
print("Q53 failures:", sum(v for (h, m), v in hist.items() if m > 1))
print("failure histogram (ordinary, rotation minimum):", dict(sorted(hist.items())))
for label, witness in first.items():
    print(label, witness)
```
