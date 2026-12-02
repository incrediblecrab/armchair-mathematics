```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations

S = "abcd"
E = tuple(tuple(int(r == j) for r in range(4)) for j in range(4))
mat, index, trans, desc = [E], {E: 0}, [[-1]*4], [0]

def step(v, i):
    u = trans[v][i]
    if u >= 0:
        return u
    cols = list(mat[v])
    c = cols[i]
    k = (1, 2)[i % 2]
    for j in ((i-1) % 4, (i+1) % 4):
        cols[j] = tuple(a+k*b for a,b in zip(cols[j], c))
    cols[i] = tuple(-b for b in c)
    M = tuple(cols)
    u = index.get(M)
    if u is None:
        u = index[M] = len(mat)
        mat.append(M)
        trans.append([-1]*4)
        desc.append(sum(1 << j for j,col in enumerate(M) if min(col) < 0))
    trans[v][i], trans[u][i] = u, v
    return u

def prod(seq, v=0):
    for i in seq:
        v = step(v, i)
    return v

@cache
def word(v):
    if v == 0:
        return ()
    m = desc[v]
    assert m
    i = (m & -m).bit_length()-1
    return word(step(v, i)) + (i,)

def text(seq):
    return "".join(S[i] for i in seq)

@cache
def name(v):
    return text(word(v)) or "e"

@cache
def length(v):
    return len(word(v))

def maximal(v):
    return desc[v] & 5 == 5

def cosmax(v):
    for i in (0, 2):
        if not (desc[v] & (1 << i)):
            v = step(v, i)
    return v

@cache
def parity(v):
    mask = 0
    for i in word(v):
        mask ^= 1 << i
    return mask

def support(mask):
    return "".join(s for i,s in enumerate(S) if mask & (1 << i)) or "0"

@cache
def down(v):
    if not v:
        return ()
    i = word(v)[-1]
    u = step(v, i)
    result = (u,) + tuple(step(d, i) for d in down(u))
    assert len(set(result)) == length(v)
    return result

tops = {}
for r in range(4):
    for direction in (1, -1):
        p = tuple((r + direction*j) % 4 for j in range(4))
        for q in permutations(range(4)):
            tops.setdefault(cosmax(prod(p+q+p)), (text(p), text(q)))

counts, qxhist, change, mindetected = (Counter() for _ in range(4))
best = {}
for w, pq in tops.items():
    I = {0}
    for i in word(w):
        I.update([step(v, i) for v in I])
    order = sorted(I, key=length)
    L = length(w)
    up = {v: [] for v in I}
    for y in order:
        for v in down(y):
            up[v].append(y)
    deg = {v: length(v)+len(up[v]) for v in I}
    MJ = [v for v in order if maximal(v)]
    positive = [v for v in MJ if deg[v] > L]
    above = dict.fromkeys(I, 0)
    byparity = [0]*16
    for j,v in enumerate(positive):
        bit = 1 << j
        above[v] = bit
        byparity[parity(v)] |= bit
    for v in reversed(order):
        if above[v]:
            for d in down(v):
                above[d] |= above[v]

    for x in MJ:
        witnesses = []
        for i in (1, 3):
            h = step(x, i)
            z = prod((i, 0, 2), x)
            if z not in I or length(z) != length(x)+3:
                continue
            assert h in I and maximal(z) and deg[h] == deg[z]
            assert parity(z)^parity(x) == (5 | (1 << i))
            counts["additive triples"] += 1
            if deg[z] > L:
                witnesses.append((i, h, z))
        if not witnesses:
            continue
        counts["pairs with positive additive z"] += 1
        eligible = sorted((y for y in up[x] if maximal(y)), key=lambda y: (length(y), name(y)))
        det = [y for y in eligible if deg[y] > L]
        qx = deg[x]-L
        unit = sum((above[x] & byparity[parity(x) ^ (1 << j)]).bit_count() for j in range(4))
        assert unit >= len(det)
        for i,h,z in witnesses:
            counts["positive additive triples"] += 1
            counts["no positive eligible endpoint"] += int(not det)
            counts["no unit-displacement positive maximal above x"] += int(unit == 0)
            counts["unit-displacement positives but no actual detector"] += int(unit > 0 and not det)
            qxhist[qx] += 1
            change[deg[z]-deg[x]] += 1
            mindetected[min((length(y)-length(x) for y in det), default=0)] += 1

            def certificate():
                partition = defaultdict(list)
                for j,y in enumerate(positive):
                    if y != x and above[x] & (1 << j):
                        partition[support(parity(x)^parity(y))].append((name(y), length(y), deg[y]))
                return dict(pq=pq, w=name(w), L=L, ideal=len(I), i=S[i],
                            x=(name(x), length(x), deg[x]), xi=(name(h), length(h), deg[h]),
                            xiac=(name(z), length(z), deg[z]),
                            eligible=[(name(y), length(y), deg[y]) for y in eligible],
                            positive_maxima_strictly_above_x_by_parity={
                                k:sorted(v) for k,v in sorted(partition.items())})
            for tag, score in (
                ("closest to flat start", (qx, len(det), unit, len(eligible), L)),
                ("fewest positive eligible endpoints", (len(det), qx, unit, len(eligible), L)),
            ):
                score += (name(w), name(x), i)
                if tag not in best or score < best[tag][0]:
                    best[tag] = (score, certificate())

print("Counts on distinct tops:", dict(counts))
print("Start defect for positive additive triples:", sorted(qxhist.items()))
print("Witness degree minus start degree:", sorted(change.items()))
print("Minimum positive eligible jump (0 = none):", sorted(mindetected.items()))
for tag,(score,cert) in best.items():
    print(tag, cert)
```
