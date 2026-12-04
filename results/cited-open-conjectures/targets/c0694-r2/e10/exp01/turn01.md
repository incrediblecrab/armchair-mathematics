```python
from itertools import permutations, combinations
from collections import defaultdict, Counter
from math import comb

# Fix the first six letters of S16. Renumber the last ten 0,...,9;
# 0 is the seventh input, and inputs 1,...,9 are F8 followed by infinity.
def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & 8:
            x ^= 0b1011
    return z

I = tuple(range(10))
gens9 = [
    [x ^ 1 for x in range(8)] + [8],
    [mul(2, x) for x in range(8)] + [8],
    [8] + [next(y for y in range(1, 8) if mul(x, y) == 1) for x in range(1, 8)] + [0],
    [mul(x, x) for x in range(8)] + [8],
]
gens = [(0,) + tuple(x + 1 for x in g) for g in gens9]
H, queue = {I}, [I]
for h in queue:
    for g in gens:
        k = tuple(g[x] for x in h)
        if k not in H:
            H.add(k)
            queue.append(k)

def even(p):
    return sum(a > b for a, b in combinations(p, 2)) % 2 == 0

assert len(H) == 1512 and all(map(even, H))
print("Within-packet nonidentity Hamming distances:",
      sorted(Counter(sum(x != y for x, y in zip(h, I)) for h in H if h != I).items()))

# Lexicographically least representative of H p, in left-to-right notation.
by3 = defaultdict(list)
for h in H:
    by3[h[1:4]].append(h)
assert len(by3) == 9*8*7 and {len(v) for v in by3.values()} == {3}
def canon(p):
    small = [v for v in range(4) if v != p[0]][:3]
    triple = tuple(p.index(v) for v in small)
    return min(tuple(p[i] for i in h) for h in by3[triple])

parts = []
for k in range(10):
    rem = [v for v in I if v != k]
    pref = (k, *rem[:3])
    parts.append(sorted({canon(pref + s) for s in permutations(rem[3:]) if even(pref + s)}))
assert [len(v) for v in parts] == [120]*10
vertices = sum(parts, [])
index = {p: i for i, p in enumerate(vertices)}

# Different parts: all forbidden input permutations move input 0.
bad = []
for a, b in combinations(range(1, 10), 2):
    for x, y in [(a, b), (b, a)]:
        r = list(I)
        r[0], r[x], r[y] = x, y, 0
        bad.append(tuple(r))
for a in range(1, 10):
    for b, c in combinations((x for x in range(1, 10) if x != a), 2):
        r = list(I)
        r[0], r[a], r[b], r[c] = a, 0, c, b
        bad.append(tuple(r))
assert len(set(bad)) == 324

# To check H p against H q it suffices to check p against H q:
# apply the same inverse source permutation to both centers.
masks = [((1 << 120) - 1) << (120*k) for k in range(10)]
allmask = (1 << 1200) - 1
adj = []
for p in vertices:
    blocked = {index[canon(tuple(p[j] for j in r))] for r in bad}
    adj.append((allmask ^ masks[p[0]]) & ~sum(1 << j for j in blocked))
assert all(((adj[i] >> j) & 1) == ((adj[j] >> i) & 1)
           for i in range(1200) for j in range(i))
print("Compatible choices in another part, histogram:",
      sorted(Counter((a & m).bit_count() for i, a in enumerate(adj)
                     for k, m in enumerate(masks) if k != i//120).items()), flush=True)

nodes = 0
def search(chosen, left, avail):
    global nodes
    nodes += 1
    if not left:
        return chosen
    k = min(left, key=lambda k: (avail & masks[k]).bit_count())
    options = avail & masks[k]
    while options:
        bit = options & -options
        j = bit.bit_length() - 1
        ans = search(chosen + [j], [l for l in left if l != k], avail & adj[j])
        if ans is not None:
            return ans
        options ^= bit
    return None

root = index[canon(I)]
sol = search([root], list(range(1, 10)), adj[root])
print("Clique DFS nodes:", nodes, "solution:", sol, flush=True)
if sol is not None:
    reps = sorted(vertices[i] for i in sol)
    print("Packet representatives, images on 0,...,9:",
          ["".join(map(str, p)) for p in reps])
    E = {bytes(p[i] for i in h) for p in reps for h in H}
    assert len(E) == 15120 and all(map(even, E))
    # Direct, independent product certificate for transpositions on the last ten.
    products = set()
    for e in E:
        buf = bytearray(e)
        for i, j in combinations(I, 2):
            buf[i], buf[j] = buf[j], buf[i]
            products.add(bytes(buf))
            buf[i], buf[j] = buf[j], buf[i]
    assert len(products) == len(E)*comb(10, 2)
    # Any product with a swap touching a fixed input determines that swap:
    # for a mixed swap, the fixed input's old value locates the other input.
    print("Even centers:", len(E), "distinct internal products:", len(products),
          "distinct S16 products:", len(products) + (120-45)*len(E))
```
