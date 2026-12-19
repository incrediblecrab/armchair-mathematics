```python
from collections import Counter
import base64, zlib
import numpy as np

# Exhaust all 2^31 simple Cayley connection sets on F_2^5.
# Quotient only by linear maps preserving the fixed hyperplane F_2^4.
def bits(x):
    x = int(x)
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def byte_tables(perms):
    p = np.left_shift(np.uint16(1), np.asarray(perms, dtype=np.uint16)).T
    out = []
    for offset in (0, 8):
        tab = np.zeros((256, p.shape[1]), dtype=np.uint16)
        for a in range(1, 256):
            b = a & -a
            tab[a] = tab[a ^ b] | p[offset + b.bit_length() - 1]
        out.append(tab)
    return out

linear = [[0]]
for _ in range(4):
    linear = [row + [x ^ d for x in row] for row in linear
              for d in range(1, 16) if d not in row]
assert len(linear) == 20160
lo, hi = byte_tables(linear)
del linear
tlo, thi = byte_tables([[v ^ t for v in range(16)] for t in range(16)])
masks = np.arange(65536, dtype=np.intp)
translated = tlo[masks & 255] | thi[masks >> 8]
canon = translated.min(axis=1)
orbit_sizes = np.bincount(canon, minlength=65536)
outer_reps = np.flatnonzero(orbit_sizes).tolist()

def parameters():
    # A connection set is (A inside the hyperplane, B on its other coset).
    # A transforms by U in GL(4,2); B transforms by the same U followed
    # by any XOR translation. First fix A, then use its exact stabilizer.
    seen_a = np.zeros(65536, dtype=bool)
    for a in range(0, 65536, 2):  # zero is never a generator
        if seen_a[a]:
            continue
        images = lo[a & 255] | hi[a >> 8]
        orb_a = np.unique(images)
        seen_a[orb_a] = True
        stab = np.flatnonzero(images == a)
        seen_b = np.zeros(65536, dtype=bool)
        for b in outer_reps:
            if seen_b[b]:
                continue
            orb_b = np.unique(canon[lo[b & 255, stab] | hi[b >> 8, stab]])
            seen_b[orb_b] = True
            yield a, b, len(orb_a) * int(orbit_sizes[orb_b].sum())

def spans(s):
    basis = [0] * 5
    for v in bits(s):
        while v:
            i = v.bit_length() - 1
            if basis[i]:
                v ^= basis[i]
            else:
                basis[i] = v
                break
    return all(basis)

def adjacency(a, b):
    x, y = translated[a].tolist(), translated[b].tolist()
    return [u | (v << 16) for u, v in zip(x, y)] + [
        v | (u << 16) for u, v in zip(x, y)]

def pentagon(A):
    closed = [v | (1 << i) for i, v in enumerate(A)]
    for a in bits(A[0]):
        for b in bits(A[a] & ~closed[0]):
            for c in bits(A[b] & ~(closed[0] | closed[a])):
                if A[c] & A[0] & ~(closed[a] | closed[b]):
                    return True
    return False

def paths(A):
    count = [0] * 7
    def visit(v, blocked, j):
        count[j] += 1
        if j == 6:
            return False
        return all(visit(w, blocked | A[v], j + 1)
                   for w in bits(A[v] & ~blocked))
    if visit(0, 1, 1):
        return [32] + [16 * count[j] for j in range(2, 7)]

# Bit i of a Python integer represents a cops-to-move state. Its index
# concatenates the five-bit relative positions of the h labelled cops.
# An XOR permutation of indices swaps blocks at each set bit of its mask.
def game_constants(h):
    size = 32 ** h
    full = (1 << size) - 1
    half = [full // ((1 << (1 << j)) + 1) for j in range(5*h)]
    strides = [1 << (5*i) for i in range(h)]
    hit = 0
    for i in range(h):
        row = full
        for j in range(5):
            row &= half[5*i + j]
        hit |= row
    return size, full, half, strides, hit

constants = {h: game_constants(h) for h in (1, 2, 3)}

def game(S, h):
    size, full, half, strides, hit = constants[h]
    def shifts(m):
        return [(1 << j, half[j]) for j in bits(m)]
    def translate(x, operations):
        for d, low in operations:
            x = ((x & low) << d) | ((x >> d) & low)
        return x
    rob = [shifts(s * sum(strides)) for s in S]
    cop = [[shifts(s * stride) for s in S] for stride in strides]
    W = hit
    rank = 0
    while True:
        R = W
        for perm in rob:
            R &= translate(W, perm)
        R |= hit
        T = R
        for axis in cop:
            V = T
            for perm in axis:
                V |= translate(T, perm)
            T = V
        if T == W:
            break
        assert T & W == W
        W = T
        rank += 1
        if W == full:
            return size, rank, None
    good = W
    for r in range(1, 32):
        good &= translate(W, shifts(r * sum(strides)))
    return good.bit_count(), rank, (full ^ W, full ^ R)

tally, hist, raw = Counter(), Counter(), Counter()
examples = {}
for a, b, weight in parameters():
    s = a | (b << 16)
    tally["all_orbits"] += 1
    tally["all_parameters"] += weight
    if not spans(s) or not spans(0xfffffffe ^ s):
        continue
    A = adjacency(a, b)
    if not pentagon(A):
        continue
    tally["connected_nonjoin_C5"] += 1
    P = paths(A)
    if P is None:
        continue
    k = max(5, 1 + max(i for i, t in enumerate(P, 1) if t))
    assert P[k-1] == 0
    h = k-3
    S = list(bits(s))
    good, rank, cert = game(S, h)
    if not good:
        print("HIT: vertices 0..31, adjacency x XOR y in S; S,k,P1..P6",
              S, k, P)
        print("Unmarked tables; little-endian bit i, cop 0 in low five bits:")
        for phase, table in zip(("cop", "robber"), cert):
            data = table.to_bytes((32**h + 7)//8, "little")
            print(phase, base64.b64encode(zlib.compress(data)).decode())
        raise SystemExit
    assert good == 32**h
    c = next((t for t in range(1, h) if game(S, t)[0]), h)
    key = k, c, rank
    hist[key] += 1
    raw[key] += weight
    examples.setdefault(key, (S, P, good))

assert tally["all_parameters"] == 2**31
print(dict(tally))
print("(k,exact c,max cop rounds with k-3 cops): hyperplane-preserving orbits / parameters")
for key in sorted(hist):
    print(key, hist[key], raw[key])
keys = [key for key in hist if key[0] == 6]
if keys:
    print("Closest k=6 example: (key, (S, counts P1..P6, winning ordered placements))")
    print(max(keys), examples[max(keys)])
```
