```python
from itertools import permutations
from collections import Counter

G = [p for p in permutations(range(5))
     if sum(p[i] > p[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0]
idx = {p: i for i, p in enumerate(G)}
mul = [[idx[tuple(p[j] for j in q)] for q in G] for p in G]
inv = [row.index(0) for row in mul]
conj = [[mul[mul[t][g]][inv[t]] for g in range(60)] for t in range(60)]

def cyclic(g):
    h, H = g, [0]
    while h:
        H.append(h)
        h = mul[h][g]
    return tuple(sorted(H))

S = sorted({cyclic(g) for g in range(60) if len(cyclic(g)) == 5})
act = []
for t in range(60):
    p = [S.index(tuple(sorted(conj[t][g] for g in H))) for H in S]
    act.append([sum(1 << p[i] for i in range(6) if v >> i & 1)
                for v in range(64)])

def rank2(vectors):
    basis = {}
    for x in vectors:
        while x:
            k = x.bit_length() - 1
            if k not in basis:
                basis[k] = x
                break
            x ^= basis[k]
    return len(basis)

# A functional on the even-weight subspace is a mask modulo 111111.
# For a class representative r, enumerate every C_G(r)-fixed functional.
# Its translates specify the whole class block of an equivariant map.
maps = []
seen = set()
for r in range(60):
    if r in seen:
        continue
    transport = {}
    for t in range(60):
        transport.setdefault(conj[t][r], t)
    seen.update(transport)
    C = [t for t in range(60) if conj[t][r] == r]
    fixed = [m for m in range(32)
             if all((act[t][m] ^ m) in (0, 63) for t in C)]
    print("class", ''.join(str(i+1) for i in G[r]), "size", len(transport),
          "centralizer-fixed functional masks", fixed)
    for m in fixed:
        if m:
            maps.append([(g, act[t][m]) for g, t in transport.items()])

assert len(seen) == 60
for wt in (2, 4):
    stats = Counter()
    for v in range(64):
        if v.bit_count() != wt:
            continue
        orb = {a[v] for a in act}
        outputs = []
        for block in maps:
            z = 0
            for g, m in block:
                if (m & v).bit_count() % 2:
                    z ^= act[g][v]
            outputs.append(z)
        stats[(len(orb), rank2(orb), tuple(outputs))] += 1
    print("weight", wt, "(orbit size, binary span rank, all nonzero block-map outputs):",
          dict(stats))
print("weight 6 orbit:", sorted({a[63] for a in act}))
```
