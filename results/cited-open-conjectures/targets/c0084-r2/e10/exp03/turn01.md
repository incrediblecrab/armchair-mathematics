```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations

S = "abcd"
E = tuple(tuple(int(r == j) for r in range(4)) for j in range(4))
mat, index, trans, desc = [E], {E: 0}, [[-1]*4], [0]

def step(v, i):
    u = trans[v][i]
    if u != -1:
        return u
    cols = list(mat[v])
    c = cols[i]
    k = 1 if i % 2 == 0 else 2
    for j in ((i-1) % 4, (i+1) % 4):
        cols[j] = tuple(a + k*b for a, b in zip(cols[j], c))
    cols[i] = tuple(-b for b in c)
    M = tuple(cols)
    u = index.get(M)
    if u is None:
        u = index[M] = len(mat)
        mat.append(M)
        trans.append([-1]*4)
        desc.append(sum(1 << j for j, col in enumerate(M) if min(col) < 0))
    trans[v][i], trans[u][i] = u, v
    return u

def product(seq, v=0):
    for i in seq:
        v = step(v, i)
    return v

@cache
def word(v):
    if not v:
        return ()
    m = desc[v]
    assert m
    i = (m & -m).bit_length()-1
    return word(step(v, i)) + (i,)

def text(seq):
    return "".join(S[i] for i in seq)

def name(v):
    return text(word(v)) or "e"

@cache
def length(v):
    return len(word(v))

@cache
def parity(v):
    m = 0
    for i in word(v):
        m ^= 1 << i
    return m

def support(m):
    return "".join(s for i, s in enumerate(S) if m >> i & 1) or "0"

def maximal(v):
    return desc[v] & 5 == 5

def cosmax(v):
    for i in (0, 2):
        if not (desc[v] >> i & 1):
            v = step(v, i)
    assert maximal(v)
    return v

@cache
def down(v):
    if not v:
        return ()
    i = word(v)[-1]
    u = step(v, i)
    # Delete the last letter, or delete an earlier one and keep the last.
    ds = (u,) + tuple(step(d, i) for d in down(u))
    assert len(ds) == len(set(ds)) == length(v)
    assert all(length(d) < length(v) for d in ds)
    return ds

tops = defaultdict(list)
for r in range(4):
    for direction in (1, -1):
        p = tuple((r + direction*j) % 4 for j in range(4))
        for q in permutations(range(4)):
            w = cosmax(product(p+q+p))
            tops[w].append((text(p), text(q)))
assert sum(map(len, tops.values())) == 192

stats, sizes, jumps, hitjumps, geom = (Counter() for _ in range(5))
sym = [(a, b, 2-a, 4-b) for a in (0, 2) for b in (1, 3)]

@cache
def image(v, g):
    return product(g[i] for i in word(v))

def orbit(w, x):
    return min((name(image(w, g)), name(image(x, g))) for g in sym)

hit_classes = {}
best = {}
def save(tag, key, build):
    if tag not in best or key > best[tag][0]:
        best[tag] = (key, build())

for w, params in tops.items():
    L = length(w)
    I = {0}
    for i in word(w):
        I.update([step(v, i) for v in I])
    order = sorted(I, key=length)
    up = {v: [] for v in order}
    for v in order:
        for d in down(v):
            up[d].append(v)
    deg = {v: length(v) + len(up[v]) for v in order}
    MJ = [v for v in order if maximal(v)]
    assert min(deg.values()) == deg[w] == L
    assert all(deg[v] == deg[cosmax(v)] for v in order)
    pos = [v for v in MJ if deg[v] > L]
    above = dict.fromkeys(order, 0)
    for j, v in enumerate(pos):
        above[v] = 1 << j
    for v in reversed(order):
        if above[v]:
            for d in down(v):
                above[d] |= above[v]

    sizes[L] += 1
    stats["ideal vertices with multiplicity"] += len(I)
    stats["maximal starts"] += len(MJ)
    for x in MJ:
        flat = deg[x] == L
        zs = []
        for i in (1, 3):
            h = step(x, i)
            if h not in I or length(h) != length(x)+1 or desc[h] & 5:
                continue
            z = product((0, 2), h)
            assert maximal(z) and length(z) == length(x)+3
            assert deg[h] == deg[z] and parity(z)^parity(x) == (5 | (1 << i))
            geom[("flat" if flat else "positive", "flat" if deg[z] == L else "positive")] += 1
            zs.append((i, h, z))

        if not flat:
            continue
        stats["flat starts"] += 1
        if zs:
            stats["flat starts with additive xiac"] += 1
        eligible = sorted((v for v in up[x] if maximal(v)), key=lambda v: (length(v), name(v)))
        detectors = [v for v in eligible if deg[v] > L]
        jump = min((length(v)-length(x) for v in detectors), default=0)
        hits = [(i, h, z) for i, h, z in zs if deg[z] > L]

        def certificate():
            ys = [v for j, v in enumerate(pos) if above[x] >> j & 1]
            partition = Counter(support(parity(v)^parity(x)) for v in ys)
            witness = min(ys, key=lambda v: (length(v), name(v)), default=None)
            return dict(pq=params[0], w=name(w), L=L, ideal=len(I),
                        x=(name(x), length(x), deg[x]),
                        xiac=[(S[i], name(h), name(z), deg[z]) for i,h,z in zs],
                        witness=None if witness is None else (name(witness), length(witness), deg[witness]),
                        positive_MJ_by_displacement=dict(sorted(partition.items())),
                        eligible=[(name(v), length(v), deg[v]) for v in eligible])

        if above[x]:
            stats["flat starts below positive defect"] += 1
            jumps[jump] += 1
            if not detectors:
                stats["counterexamples"] += 1
                save("counterexample", (-L, -len(eligible)), certificate)
            else:
                save("critical example", (jump, -len(detectors), bool(hits), -len(eligible), -L), certificate)
        if zs:
            save("flat additive example", (bool(hits), bool(above[x]), -len(eligible), -L), certificate)
        if hits:
            stats["target hit starts"] += 1
            stats["target hit triples"] += len(hits)
            hitjumps[jump] += 1
            key = orbit(w, x)
            if key not in hit_classes:
                hit_classes[key] = [0, certificate()]
            hit_classes[key][0] += 1

print("192 parameters;", len(tops), "distinct tops; length histogram:", sorted(sizes.items()))
print("Counts on distinct tops:", dict(stats))
print("Additive (w,x,i) by (status of x,status of xiac):", dict(geom))
print("First eligible positive jump (0 = none): all critical", dict(jumps), "target hits", dict(hitjumps))
print("Target hit orbits under independent swaps a/c, b/d:", len(hit_classes))
for key, (n, cert) in sorted(hit_classes.items())[:30]:
    print("HIT orbit size", n, cert)
for tag, (_, cert) in best.items():
    print(tag, cert)
```
