```python
from itertools import combinations, pairwise
from math import comb

bits = "000000000001111111111111110000011111111111110000101000000000111111111111111000111111111111100101010000000111111111111101011111111111110010101111111111111100101010000000111111111111000000110111111111000000010111111110000000111111111000100111111111000000011111110000001111111000001111111000011010100001101010001101010011010101101010000000000000000000000"
n = 27
V = range(n)
assert len(bits) == comb(n, 2) and bits.count("1") == 199
blue = [[False] * n for _ in V]
for (i, j), bit in zip(combinations(V, 2), bits, strict=True):
    blue[i][j] = blue[j][i] = bit == "1"

def cycles(order):
    return sum(blue[a][b] and blue[b][c] and blue[c][d] and blue[d][a]
               for a, b, c, d in combinations(order, 4))

seed_cycles = cycles(V)
print("seed blue C4:", seed_cycles, "of", comb(n, 4), flush=True)
assert seed_cycles == 0

def red_supports(order):
    supports = {}
    def visit(lo, hi, prev, left, take_low, mask, orientation):
        if left == 0:
            supports[mask] = supports.get(mask, 0) | orientation
            return
        choices = range(lo, hi - left + 2) if take_low else range(lo + left - 1, hi + 1)
        for pos in choices:
            v = order[pos]
            if prev is None or not blue[prev][v]:
                visit(pos + 1 if take_low else lo, hi if take_low else pos - 1,
                      v, left - 1, not take_low, mask | (1 << v), orientation)
    visit(0, n - 1, None, 8, True, 0, 1)
    visit(0, n - 1, None, 8, False, 0, 2)
    return supports

def hit(supports, deleted=0, budget=3):
    edge = next((s for s in supports if not s & deleted), None)
    if edge is None:
        return deleted
    if budget:
        while edge:
            v = edge & -edge
            result = hit(supports, deleted | v, budget - 1)
            if result is not None:
                return result
            edge ^= v
    return None

triples = list(combinations(V, 3))
best = None
solutions = 0
print("cut normal reflected union min_surviving_supports best_deleted_original_labels", flush=True)
for cut in V:
    order = [(cut + i) % n for i in V]
    supports = red_supports(order)
    branch_result = hit(supports)

    # Count distinct surviving supports for every triple, including near misses.
    m = len(supports)
    packed = [bytearray((m + 7) // 8) for _ in V]
    for j, mask in enumerate(supports):
        while mask:
            v = mask & -mask
            packed[v.bit_length() - 1][j // 8] |= 1 << (j % 8)
            mask ^= v
    full = (1 << m) - 1
    avoids = [full ^ int.from_bytes(row, "little") for row in packed]
    scores = [(avoids[a] & avoids[b] & avoids[c]).bit_count() for a, b, c in triples]
    minimum = min(scores)
    deleted = triples[scores.index(minimum)]
    solutions += scores.count(0)
    assert (branch_result is not None) == (minimum == 0)
    print(cut, sum(bool(x & 1) for x in supports.values()),
          sum(bool(x & 2) for x in supports.values()), m, minimum, deleted, flush=True)
    if best is None or minimum < best[0]:
        best = minimum, cut, deleted

minimum, cut, deleted = best
order = [v for i in V if (v := (cut + i) % n) not in deleted]
p = (0, 7, 1, 6, 2, 5, 3, 4)
edges = tuple(pairwise(p))
ref_edges = tuple((7 - i, 7 - j) for i, j in edges)
normal = reflected = union = checked = 0
for s in combinations(order, 8):
    f = all(not blue[s[i]][s[j]] for i, j in edges)
    r = all(not blue[s[i]][s[j]] for i, j in ref_edges)
    normal += f
    reflected += r
    union += f or r
    checked += 1
bc = cycles(order)
assert checked == 735471 and comb(len(order), 4) == 10626
assert union == minimum and bc == 0
print("successful cut/triple pairs:", solutions, "of", n * len(triples))
print("global best (surviving supports, cut, deleted original labels):", best)
print("direct K24 counts (normal, reflected, union, blue C4):", normal, reflected, union, bc)
if minimum == 0:
    print("K24 blue bits:", "".join(str(int(blue[a][b])) for a, b in combinations(order, 2)))
```
