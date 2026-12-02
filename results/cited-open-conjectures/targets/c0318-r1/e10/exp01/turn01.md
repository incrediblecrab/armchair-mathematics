```python
from collections import Counter
from functools import cache
from pathlib import Path
import hashlib
import pickle
import tempfile
import numpy as np

n = 14
target = 58787
out = Path(tempfile.mkdtemp(prefix="kalai14-"))
print("artifact directory:", out, flush=True)

chords = [(a, b) for a in range(n) for b in range(a + 2, n)
          if (a, b) != (0, n - 1)]
bit = {c: 1 << i for i, c in enumerate(chords)}
ear = bit[0, 2]
ears = sum(bit[c] for c in chords if c[1] - c[0] in (2, n - 2))
assert len(chords) == 77 and ears.bit_count() == 14

def indices(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def perm(f):
    return [bit[tuple(sorted((f(a) % n, f(b) % n)))] for a, b in chords]

rotation = perm(lambda a: a + 1)
reflection = perm(lambda a: -a)
cross = [sum(bit[c, d] for c, d in chords if a < c < b < d or c < a < d < b)
         for a, b in chords]

def move(x, permutation):
    return sum(permutation[k] for k in indices(x))

@cache
def triangulate(a, b):
    if b - a <= 2:
        return (0,)
    return tuple(left | right | bit.get((a, k), 0) | bit.get((k, b), 0)
                 for k in range(a + 1, b)
                 for left in triangulate(a, k)
                 for right in triangulate(k, b))

all_masks = triangulate(0, 13)
unseen = set(all_masks)
assert len(unseen) == len(all_masks) == 208012
del all_masks
triangulate.cache_clear()
orbits = []
for r in sorted(unseen):
    if r not in unseen:
        continue
    assert r.bit_count() == 11 and all(not (r & cross[k]) for k in indices(r))
    orb = []
    x = r
    while True:
        unseen.remove(x)
        orb.append(x)
        x = move(x, rotation)
        if x == r:
            break
    orbits.append(tuple(orb))
assert not unseen
N = len(orbits)
length = [len(o) for o in orbits]
quota = [sum(bool(x & ear) for x in o) for o in orbits]
assert Counter(length) == {7: 132, 14: 14792}
assert all(14*q == len(o)*(o[0] & ears).bit_count() for o, q in zip(orbits, quota))
assert sum(quota) == target - 1
print("(orbit length, quota):", sorted(Counter(zip(length, quota)).items()),
      "quota sum:", sum(quota), flush=True)

rep_index = {o[0]: i for i, o in enumerate(orbits)}
mirror = []
for o in orbits:
    x = move(o[0], reflection)
    while x not in rep_index:
        x = move(x, rotation)
    mirror.append(rep_index[x])
assert all(mirror[j] == i and quota[i] == quota[j] for i, j in enumerate(mirror))

def rol(m, k, L):
    return ((m << k) | (m >> (L - k))) & ((1 << L) - 1)

# Any chord and its one-step translate cross, so intersecting local
# subsets never use consecutive rotation positions. Verify this below.
images, canonical, reflected, supers = {}, {}, {}, {}
for L in (7, 14):
    images[L], canonical[L] = {}, {}
    for p in range(1 << L):
        if p in canonical[L] or p & rol(p, 1, L):
            continue
        a = tuple(sorted({rol(p, k, L) for k in range(L)}))
        images[L][p] = a
        canonical[L].update(dict.fromkeys(a, p))
    for p in images[L]:
        reflected[L, p] = canonical[L][sum(1 << ((-k) % L) for k in indices(p))]
        supers[L, p] = frozenset(
            t for t, a in images[L].items() if any((v & p) == p for v in a))

@cache
def initial(L, adj):
    assert not (adj & 2) and adj & 1
    return tuple(p for p in images[L]
                 if all((rol(adj, k, L) & p) == p for k in indices(p)))

legal = []
incidence = np.zeros((77, N), dtype=np.uint16)
for i, o in enumerate(orbits):
    L = len(o)
    adj = sum(1 << k for k, x in enumerate(o) if x & o[0])
    legal.append(initial(L, adj))
    col = [0] * 77
    for j, x in enumerate(o):
        flag = (1 << j) * (129 if L == 7 else 1)
        for k in indices(x):
            col[k] |= flag
    incidence[:, i] = col

@cache
def seed_shapes(V, q):
    return tuple(p for p in V if p.bit_count() == q + 1)

@cache
def containing_max(L, V, p):
    return max(t.bit_count() for t in V if t in supers[L, p])

def scores(L, V):
    # Subset maximum transform: h[A] = max{|U| : U allowed, U subset A}.
    h = np.zeros(1 << L, dtype=np.uint8)
    for t in V:
        h[list(images[L][t])] = t.bit_count()
    for j in range(L):
        step = 1 << j
        v = h.reshape(-1, 2 * step)
        np.maximum(v[:, step:], v[:, :step], out=v[:, step:])
    return h if L == 14 else np.tile(h, 128)

domain = np.arange(1 << 14, dtype=np.uint32)
@cache
def availability_filter(p):
    # B records target rotations meeting source rotation zero.
    # Those meeting source rotation k form rol(B,k).
    f = np.full(len(domain), (1 << 14) - 1, dtype=np.uint32)
    for k in indices(p):
        f &= rol(domain, k, 14)
    return f.astype(np.uint16)

def labelled_count():
    return sum(sum(len(images[L][p]) for p in seed_shapes(V, q))
               for L, V, q in zip(length, legal, quota))

print("initial labelled seeds:", labelled_count(), flush=True)
digest = hashlib.sha256()
with (out / "seed-bounds.tsv").open("wb") as trace:
    rnd = 0
    while True:
        rnd += 1
        tables, blocks, starts = {}, [], []
        for L, V in zip(length, legal):
            key = (L, V)
            if key not in tables:
                tables[key] = len(blocks) << 14
                blocks.append(scores(L, V))
            starts.append(tables[key])
        flat = np.concatenate(blocks)
        starts = np.asarray(starts, dtype=np.int32)
        unconditional = int(flat[starts + 16383].sum(dtype=np.int32))
        print("round", rnd, "unconditional:", unconditional, flush=True)
        killed = [set() for _ in orbits]
        tested = tested_labels = survivors = surviving_labels = 0
        largest = -1
        for i, o in enumerate(orbits):
            j, L, V = mirror[i], length[i], legal[i]
            if j < i:
                continue
            B = None
            for p in seed_shapes(V, quota[i]):
                pr = reflected[L, p]
                if j == i and pr < p:
                    continue
                assert pr in legal[j]
                if B is None:
                    B = np.bitwise_or.reduce(incidence[list(indices(o[0]))], axis=0)
                A = availability_filter(p)[B]
                if tested % 503 == 0:
                    t = (i + 9173) % N
                    direct = sum(1 << h for h, z in enumerate(orbits[t])
                                 if all(z & o[k] for k in indices(p)))
                    assert direct == (int(A[t]) & ((1 << length[t]) - 1))
                ix = starts + A
                bound = (int(flat[ix].sum(dtype=np.int32)) - int(flat[ix[i]])
                         + containing_max(L, V, p))
                multiplicity = len(images[L][p]) * (1 if i == j and p == pr else 2)
                tested += 1
                tested_labels += multiplicity
                largest = max(largest, bound)
                line = f"{rnd}\t{o[0]:x}\t{p:x}\t{multiplicity}\t{bound}\n".encode()
                trace.write(line)
                digest.update(line)
                if bound >= target:
                    survivors += 1
                    surviving_labels += multiplicity
                else:
                    killed[i].update(supers[L, p])
                    killed[j].update(supers[L, pr])
        assert tested_labels == labelled_count()
        legal = [tuple(t for t in V if t not in bad) for V, bad in zip(legal, killed)]
        assert surviving_labels == labelled_count()
        after = sum(max(t.bit_count() for t in V) for V in legal)
        print("tested reps/labelled:", tested, tested_labels,
              "max seed bound:", largest, "surviving reps/labelled:", survivors,
              surviving_labels, "next unconditional:", after, flush=True)
        trace.flush()
        if survivors == 0:
            assert after == 58786
            print("EXACT MAXIMUM:", after, "attained by chord (0,2)", flush=True)
            break
        if survivors == tested:
            with (out / "fixed-point.pkl").open("wb") as fp:
                pickle.dump((chords, orbits, quota, mirror, legal), fp)
            print("FIXED POINT: residual instance saved; not a counterexample.", flush=True)
            break
print("seed-bound trace SHA-256:", digest.hexdigest(), flush=True)
```
