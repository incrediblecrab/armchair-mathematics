```python
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
from tempfile import mkdtemp
import base64, json, struct, zlib
from sympy.combinatorics import Permutation, PermutationGroup

work = Path("derangement224-jhr76vsg")
if not (work / "cyclic.py").is_file():
    work = Path(mkdtemp(prefix="derangement224-mcl-", dir="."))
print("Artifact directory:", work, flush=True)

# McLaughlin graph from the Witt design S(4,7,23), with distinguished point 22.
poly = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
words = [0]
for j in range(12):
    words += [x ^ (poly << j) for x in words]
blocks = sorted(x for x in words if x.bit_count() == 7)
assert len(blocks) == 253
assert len({s for x in blocks
            for s in combinations([i for i in range(23) if x >> i & 1], 4)}) == 8855
n = 275
adj = [0] * n
def edge(i, j):
    adj[i] |= 1 << j
    adj[j] |= 1 << i

for j, x in enumerate(blocks):
    special = x >> 22
    for i in range(22):
        if (x >> i & 1) != special:
            edge(i, 22+j)
    for k in range(j):
        y = blocks[k]
        if (x & y).bit_count() == (1 if y >> 22 == special else 3):
            edge(22+j, 22+k)
assert all(a.bit_count() == 112 for a in adj)
assert all((adj[i] & adj[j]).bit_count() == (30 if adj[i] >> j & 1 else 56)
           for i in range(n) for j in range(i))

# Exact graph-isomorphism backtracking. Images are never accepted just
# because the refinement has become discrete: every edge is checked.
rng = Random(22404)
full = (1 << n) - 1
def automorphism():
    def extend(cells, pairs):
        if not cells:
            p = dict(pairs)
            a = [p[i] for i in range(n)]
            assert all((adj[i] >> j & 1) == (adj[a[i]] >> a[j] & 1)
                       for i in range(n) for j in range(i))
            return Permutation(a)
        pos = min(range(len(cells)), key=lambda k: cells[k][0].bit_count())
        A, B = cells[pos]
        i = (A & -A).bit_length() - 1
        cand = []
        while B:
            b = B & -B
            cand.append(b.bit_length() - 1)
            B ^= b
        rng.shuffle(cand)
        src = []
        for u, v in cells:
            u &= ~(1 << i)
            on = u & adj[i]
            src.append((on, u ^ on, on.bit_count(), v))
        for j in cand:
            nxt = []
            for u1, u0, k, v in src:
                v &= ~(1 << j)
                on = v & adj[j]
                if on.bit_count() != k:
                    break
                if u1:
                    nxt.append((u1, on))
                if u0:
                    nxt.append((u0, v ^ on))
            else:
                r = extend(nxt, pairs+[(i,j)])
                if r is not None:
                    return r
        return None
    return extend([(full, full)], [])

# Aut(graph)=McL:2; commutators therefore lie in the simple McL.
target = 898128000
gens = []
last = automorphism()
for _ in range(16):
    p = automorphism()
    c = last**-1 * p**-1 * last * p
    last = p
    if not gens or not G.contains(c):
        gens.append(c)
        G = PermutationGroup(gens)
        print("Generated commutator subgroup order:", G.order(), flush=True)
        assert target % G.order() == 0
        if G.order() == target:
            break
assert G.order() == target and G.is_transitive()
for _ in range(40):
    pair = [G.coset_unrank(rng.randrange(target)) for _ in range(2)]
    if PermutationGroup(pair).order() == target:
        break
else:
    pair = gens
arrays = [p.array_form for p in pair]
(work/"mcl-gens.json").write_text(json.dumps(arrays))
packed = struct.pack("<" + "H"*(n*len(arrays)), *(v for a in arrays for v in a))
print("McL generators, consecutive 275-entry rows of little-endian uint16, zlib/base85:")
print(base64.b85encode(zlib.compress(packed,9)).decode())
print("Earlier HS cyclic table available:", (work/"hs.json").is_file())
```
