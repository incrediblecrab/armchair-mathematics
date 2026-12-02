```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product

# A matrix is the tuple of its four simple-root image columns.
E = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))
mat, index, trans, desc = [E], {E: 0}, [[-1]*4], [0]

def step(x, s):
    k = trans[x][s]
    if k >= 0:
        return k
    A = mat[x]
    h = A[s]
    B = tuple(tuple(-v for v in h) if j == s else
              tuple(u+v for u, v in zip(col, h)) for j, col in enumerate(A))
    k = index.get(B)
    if k is None:
        k = len(mat)
        index[B] = k
        mat.append(B)
        trans.append([-1]*4)
        desc.append(sum(1 << j for j, col in enumerate(B) if sum(col) < 0))
    trans[x][s] = k
    trans[k][s] = x
    return k

def walk(x, word):
    for s in word:
        x = step(x, s)
    return x

def last(x):
    m = desc[x]
    return (m & -m).bit_length()-1

@cache
def red(x):
    if x == 0:
        return ()
    s = last(x)
    return red(step(x, s)) + (s,)

def text(x):
    return ''.join("abcd"[s] for s in red(x)) or "e"

def maximal(x):
    return (desc[x] & 3) == 3

def lift(x):
    while not maximal(x):
        x = step(x, 0 if not (desc[x] & 1) else 1)
    return x

@cache
def down(y):
    # Deletions of red(p)s: delete in red(p) and multiply by s,
    # even on a descent; the last deletion gives p itself.
    if y == 0:
        return ()
    s = last(y)
    p = step(y, s)
    edges = tuple(step(h, s) for h in down(p)) + (p,)
    assert len(edges) == len(set(edges)) == len(red(y))
    return edges

def leftroot(x, y):
    i = down(y).index(x)
    word = red(y)
    beta = mat[walk(0, word[:i])][word[i]]
    assert min(beta) >= 0
    # Verify y = s_beta x using the Cartan matrix 3I - 11^T.
    for u, v in zip(mat[x], mat[y]):
        pairing = 3*sum(b*c for b, c in zip(beta, u)) - sum(beta)*sum(u)
        assert tuple(c-pairing*b for c, b in zip(u, beta)) == v
    return beta

def leq(x, y):
    for s in reversed(red(y)):
        if desc[x] & (1 << s):
            x = step(x, s)
    return x == 0

U, V = (2,0,1,0), (0,3,0,1)  # a(dr)a = adab
F = {'U': U, 'u': U[::-1], 'V': V, 'v': V[::-1]}
aliases = defaultdict(list)
raw, retained = Counter(), Counter()
for n in (2, 3, 4):
    for p in product(F, repeat=n):
        if len({f.upper() for f in p}) != 2:
            continue
        raw[n] += 1
        g = 0
        for f in p:
            g = walk(g, F[f])
        w = lift(g)
        if len(red(w)) <= 16:
            aliases[w].append(''.join(p))
            retained[n] += 1

print("Lowercase factors are inverses. Raw/retained products by factor count:",
      sorted(raw.items()), sorted(retained.items()), "distinct tops:", len(aliases),
      flush=True)

total, bylen, detector_hist = Counter(), defaultdict(Counter), Counter()
eligible_tops, misses = [], []
best_key = best_record = None
for w in sorted(aliases, key=lambda h: (len(red(h)), text(h))):
    L = len(red(w))
    I = {0}
    for s in red(w):
        I |= {step(x, s) for x in I}
    order = sorted(I, key=lambda h: (-len(red(h)), h))
    up = {x: [] for x in I}
    for y in order:
        for x in down(y):
            up[x].append(y)
    d = {x: len(down(x))+len(up[x]) for x in I}
    assert d[w] == L and min(d.values()) >= L
    starts = [x for x in order if maximal(x)]
    assert len(I) == 6*len(starts)
    assert all(d[x] == d[step(x, 0)] == d[step(x, 1)] for x in I)

    # Propagate witnesses through ALL covers before inspecting any detector.
    witness = {z: z for z in I if d[z] > L}
    for y in order:
        if y in witness:
            for x in down(y):
                if len(red(x))+1 == len(red(y)):
                    witness.setdefault(x, witness[y])

    row = Counter(tops=1, maximal_pairs=len(starts),
                  zero=sum(d[x] == L for x in starts))
    for x in starts:
        if d[x] != L or x not in witness:
            continue
        z = witness[x]
        assert leq(x, z) and leq(z, w) and d[z] > L
        row['eligible'] += 1
        positive = [y for y in up[x] if d[y] > L]
        maxup = sorted((y for y in up[x] if maximal(y)),
                       key=lambda y: (len(red(y)), text(y)))
        detectors = [y for y in maxup if d[y] > L]
        covers = [y for y in detectors if len(red(y)) == len(red(x))+1]
        detector_hist[len(covers), len(detectors)] += 1
        row['positive_edges'] += len(positive)
        row['positive_maximal_edges'] += len(detectors)
        lost = []
        for y in positive:
            if not maximal(y):
                root = leftroot(x, y)
                if root[2] and root[3]:
                    lost.append((text(y), d[y], root,
                                 ''.join('ab'[j] for j in (0,1) if not desc[y] & (1 << j))))
        row['starts_with_mixed_root_loss'] += bool(lost)
        row['mixed_root_losses'] += len(lost)
        row['no_detecting_cover'] += not covers
        row['no_detector'] += not detectors

        key = (not bool(lost), len(detectors), len(covers), L, text(x), text(w))
        if not covers or best_key is None or key < best_key:
            record = dict(product=aliases[w][0], x=(text(x), d[x]),
                          w=(text(w), d[w]), z=(text(z), d[z]),
                          maximal_up=[(text(y), d[y]) for y in maxup],
                          mixed_losses=sorted(lost))
            if not covers:
                misses.append(record)
            if best_key is None or key < best_key:
                best_key, best_record = key, record
    if row['eligible']:
        eligible_tops.append((aliases[w], text(w), row['eligible']))
    total.update(row)
    bylen[L].update(row)

print("TOTAL", dict(total))
print("L : tops, maximal pairs, zero starts, eligible, no detecting cover, no detector")
for L, r in sorted(bylen.items()):
    print(L, *(r[k] for k in ('tops','maximal_pairs','zero','eligible',
                              'no_detecting_cover','no_detector')))
print("Eligible tops (all factor aliases, reduced top, eligible count):")
for item in eligible_tops:
    print(item)
print("Histogram (positive maximal covers, all positive maximal neighbors):",
      sorted(detector_hist.items()))
print("Every eligible pair without a detecting maximal cover:", len(misses))
for record in misses:
    print(record)
print("Diagnostic example (word, full degree); mixed losses also give left root and lost descents:",
      best_record)
```
