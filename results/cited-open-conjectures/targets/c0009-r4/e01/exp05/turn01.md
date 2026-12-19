```python
import itertools
import time
from collections import Counter
import numpy as np

rng = np.random.default_rng(470901)
labels = [x for x in range(32) if x.bit_count() % 2 == 0]
dup = {0, 3, 29, 30}
tokens = np.array(labels + sorted(dup), dtype=np.uint8)
red = np.array([x.bit_count() != 4 for x in range(32)])
n, batch = len(tokens), 384
rows = np.arange(batch)
clock = time.monotonic
start = clock()

# Affine Clebsch label symmetries preserving the token multiset.
tables = set()
for p in itertools.permutations(range(5)):
    perm = [sum(((x >> i) & 1) << p[i] for i in range(5)) for x in range(32)]
    for t in dup:
        g = [y ^ t for y in perm]
        if {g[x] for x in dup} == dup:
            tables.add(bytes(g + list(range(32, 256))))
def canon(w):
    s = bytes(w)
    return min(v.translate(t) for v in (s, s[::-1]) for t in tables)

def score(w):
    m, k = w.shape
    A = B = np.ones((m, k), dtype=np.uint8)
    U = V = np.ones((m, k), dtype=np.float64)
    L = np.ones(m, dtype=np.uint8)
    mass = np.full(m, 2.0)
    for d in range(1, k):
        r = red[w[:, :-d] ^ w[:, d:]]
        a, b = A[:, :-1], B[:, 1:]
        u, v = U[:, :-1], V[:, 1:]
        # A fixes the left starting vertex, B the right. Either skip
        # the opposite extreme or take its red edge and switch sides.
        A, B = np.maximum(a, (b + 1) * r), np.maximum(b, (a + 1) * r)
        U, V = u + (32.0 * r) * v, v + (32.0 * r) * u
        L = np.maximum(L, np.maximum(A[:, -1], B[:, 0]))
        mass += U[:, -1] + V[:, 0]
    # L is exact. The weighted path count only breaks ties/guides moves.
    return L, np.log(mass) / np.log(32.0)

def literal_count(word, k):
    order = [i // 2 if i % 2 == 0 else k - 1 - i // 2 for i in range(k)]
    ans = [0, 0]
    it = itertools.combinations(range(len(word)), k)
    while chunk := list(itertools.islice(it, 8192)):
        s = np.asarray(word, dtype=np.uint8)[np.array(chunk)]
        for t, ix in enumerate((order, [k - 1 - x for x in order])):
            z = s[:, ix]
            ans[t] += int(np.all(red[z[:, 1:] ^ z[:, :-1]], axis=1).sum())
    return ans

test = np.stack([rng.permutation(tokens)[:10] for _ in range(6)])
ls, _ = score(test)
for w, l in zip(test, ls):
    assert max(k for k in range(2, 11) if sum(literal_count(w, k))) == l
triangles = sum(not any(red[int(tokens[i] ^ tokens[j])] for i, j in itertools.combinations(c, 2))
                for c in itertools.combinations(range(n), 3))
print("N, blue triangles, label stabilizer size:", n, triangles, len(tables), flush=True)

def mutate(w):
    z = w.copy()
    i, j = rng.integers(n, size=(2, len(z)))
    typ = rng.integers(10, size=len(z))
    z[rows, i], z[rows, j] = w[rows, j], w[rows, i]
    ix = np.flatnonzero(typ >= 5)
    x = np.arange(n)[None, :]
    l, h = np.minimum(i[ix], j[ix])[:, None], np.maximum(i[ix], j[ix])[:, None]
    inside = (l <= x) & (x <= h)
    t = typ[ix, None]
    source = np.where(t < 7, l+h-x, np.where(t < 9, np.where(x == h, l, x+1),
                                               np.where(x == l, h, x-1)))
    z[ix] = w[ix[:, None], np.where(inside, source, x)]
    return z

archive = {}
def retain(w, l, s):
    for i in np.lexsort((s, l))[:12]:
        key = canon(w[i])
        archive[key] = (int(l[i]), float(s[i]))
    if len(archive) > 90:
        best = sorted(archive, key=archive.get)[:60]
        save = [(k, archive[k]) for k in best]
        archive.clear()
        archive.update(save)

evaluations = epochs = 0
raw, cooled = Counter(), Counter()
target = False
while clock() - start < 238 and not target:
    w = np.stack([rng.permutation(tokens) for _ in range(batch)])
    l, s = score(w)
    raw.update(map(int, l))
    if archive:
        elite = sorted(archive, key=archive.get)[:40]
        for j in range(batch // 2):
            w[j] = np.frombuffer(elite[rng.integers(len(elite))], np.uint8)
        for _ in range(3):
            z = mutate(w)
            w[:batch//2] = z[:batch//2]
        l, s = score(w)
    evaluations += batch
    for step in range(420):
        z = mutate(w)
        ll, ss = score(z)
        evaluations += batch
        if ll.min() <= 8:
            retain(z, ll, ss)
            target = True
            break
        if step % 30 == 0:
            retain(z, ll, ss)
        temp = (0.32 * (0.012 / 0.32)**(step/419)) * np.tile([0.45, 0.8, 1.4, 2.4], batch//4)
        delta = (ll.astype(float) - l) * 0.40 + ss - s
        take = delta <= -temp * np.log(np.maximum(rng.random(batch), 1e-300))
        w[take], l[take], s[take] = z[take], ll[take], ss[take]
        if step % 12 == 0 and clock() - start >= 238:
            break
    retain(w, l, s)
    cooled.update(map(int, l))
    epochs += 1
    if epochs == 1:
        k = min(archive, key=archive.get)
        print("first epoch best:", archive[k][0], list(k), flush=True)

print("evaluations, epochs:", evaluations, epochs)
print("random-start L histogram:", sorted(raw.items()))
print("epoch-end L histogram:", sorted(cooled.items()))
for key in sorted(archive, key=archive.get)[:3]:
    word = list(key)
    L = int(score(np.array([word], dtype=np.uint8))[0][0])
    print("order:", word, "L:", L, "margin:", 2*n+1-5*L,
          "counts at L [identity, reflection]:", literal_count(word, L),
          "counts at L+1:", literal_count(word, L+1), flush=True)
```
