```python
from itertools import product, combinations
from math import prod
from time import monotonic

# Decide whether any completion attains 18. Each bit represents one mark
# assignment. An explicit blue AP19 eliminates every assignment and apex
# gap for which the same 19 vertices still give the same blue traversal.
sizes = (9, 9, 8, 8, 8)
M = prod(sizes)
ALL = (1 << M) - 1
strides, mark_masks = [], []
stride = 1
for d in sizes:
    strides.append(stride)
    repeat = ALL // ((1 << (stride * d)) - 1)
    mark_masks.append([(((1 << stride) - 1) << (j * stride)) * repeat
                       for j in range(d)])
    stride *= d

def red(x, y):
    if 10 in (x, y):
        return 5 <= min(x, y) < 10
    return (x < 5 or y < 5) and (x-y) % 5 in (1, 4)

B = [[not red(x, y) for y in range(11)] for x in range(11)]
U = 1 << 44
weight = [U + (1 << j) for j in range(43)]

def witness(word, target):
    # A packed state contains both length and its vertex-set certificate.
    n = len(word)
    col = weight[:n]
    for i in range(n-2, -1, -1):
        row = weight[i]
        wi, blue = row, B[word[i]]
        for j in range(i+1, n):
            if blue[word[j]]:
                l, r = wi + col[j], weight[j] + row
                if l >= target * U:
                    mask = l % U
                    verts = [v for v in range(n) if mask >> v & 1]
                    return [verts[t//2 if t%2 == 0 else -1-t//2]
                            for t in range(target)]
                if l > row:
                    row = l
                if r > col[j]:
                    col[j] = r
    return None

def rotate(w, r):
    return w[r:] + w[:r]

def search(base):
    pos = [[i for i, x in enumerate(base) if x == t] for t in range(5)]
    masks = [0]*42
    for t in range(5):
        for i, mask in zip(pos[t], mark_masks[t]):
            masks[i] = mask

    # A single marked pair already forcing AP19 in the original order
    # excludes that pair in every full marking and every apex gap.
    eligible = ALL
    for t in range(5):
        for i, j in product(pos[t], pos[(t+1)%5]):
            if not (eligible & masks[i] & masks[j]):
                continue
            w = base.copy()
            w[i] += 5
            w[j] += 5
            if witness(w, 19) is not None:
                eligible &= ~(masks[i] & masks[j])

    alive = [eligible]*43
    cuts = 0
    for gap in range(43):
        while alive[gap]:
            bit = alive[gap] & -alive[gap]
            h = bit.bit_length()-1
            marks = [pos[t][(h//strides[t]) % sizes[t]] for t in range(5)]
            w = base.copy()
            for i in marks:
                w[i] += 5
            w.insert(gap, 10)
            p = witness(w, 19)
            if p is None:
                p18 = witness(w, 18)
                assert p18 and all(B[w[i]][w[j]] for i,j in zip(p18,p18[1:]))
                return cuts, (marks, gap, p18, w)
            assert all(B[w[i]][w[j]] for i,j in zip(p,p[1:]))

            # Convert post-insertion ranks back to fixed IDs; 42 is apex.
            p = [42 if v == gap else v-int(v > gap) for v in p]
            cover = ALL
            for i, j in zip(p, p[1:]):
                if 42 in (i, j):
                    cover &= ~masks[min(i,j)]
                elif red(base[i], base[j]):
                    cover &= masks[i] & masks[j]
            assert cover & bit
            lo, hi = 0, 42
            if 42 in p:
                lo = max((i+1 for i in p if i < gap), default=0)
                hi = min((i for i in p if gap <= i < 42), default=42)
            for g in range(lo, hi+1):
                alive[g] &= ~cover
            cuts += 1
    return cuts, None

a, b = [0,2]*8+[0], [1,3]*8+[1]
pool = []
for r, s in product(range(17), repeat=2):
    base = rotate(a,r) + [4]*8 + rotate(b,s)
    if witness(base,19) is None:
        assert witness(base,18) is not None
        pool.append((r,s,base))
assert len(pool) == 170
started = monotonic()
totalcuts = excluded = 0
for r,s,base in pool:
    cuts, hit = search(base)
    totalcuts += cuts
    if hit:
        marks,gap,p,w = hit
        print("EXACT FAMILY MINIMUM 18; rotations", (r,s),
              "marks by type (1-based before insertion)", [i+1 for i in marks],
              "original vertices before apex", gap)
        print("AP18 traversal (1-based after insertion)", [i+1 for i in p])
        print("red edges",sum(red(x,y) for x,y in combinations(w,2)),
              "red triangles",sum(red(x,y) and red(y,z) and red(z,x)
                                  for x,y,z in combinations(w,3)))
        break
    excluded += 1
    if excluded % 20 == 0:
        print("18-scoring base words exhausted", excluded, "cuts", totalcuts, flush=True)
    if monotonic()-started > 240 and excluded < len(pool):
        print("Partial: next pool index",excluded,"cuts",totalcuts,flush=True)
        break
else:
    print("EXACT FAMILY MINIMUM 19 (upper witness from turn 1).",
          "Base words excluded before completion:",289-len(pool),
          "additional base words exhausted:",excluded,
          "additional witness cuts after single-pair pruning:",totalcuts,
          "rotation/mark/gap combinations covered:",289*43*M)
```
