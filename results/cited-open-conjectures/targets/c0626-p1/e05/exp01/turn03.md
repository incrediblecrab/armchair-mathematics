```python
from functools import cache
from itertools import permutations, product, groupby
from collections import Counter
from math import comb
import numpy as np

# Independent enumeration: do not merge any partial matrices. Sort rows by
# (number of ones, number of twos, tag, lexicographic prefix) and columns
# lexicographically. Such a form exists: minimize the row-major matrix over
# column permutations and row permutations respecting (ones,twos,tag).
G = 2187
E = np.arange(G)
powers = 3**np.arange(7)
D = ((E[:, None] // powers) % 3).astype(np.uint8)
A = np.zeros((G, G), dtype=np.uint16)
for j in range(7):
    A += ((D[:, j, None] + D[None, :, j]) % 3).astype(np.uint16) * int(powers[j])
neg = A[E, E]
NA = neg[A]
p = (D == 1).sum(axis=1).astype(np.uint8)
m = (D == 2).sum(axis=1).astype(np.uint8)
R = np.flatnonzero(D.sum(axis=1) % 3 == 2)
rows = [tuple(map(int, D[r])) for r in R]
typ = 8*p[R].astype(np.int32) + m[R]
lex = D[R] @ powers[::-1]
rank = np.stack([(3*typ + q)*G + lex for q in range(3)])
pp, mm = p[A[:, R]], m[A[:, R]]

def mask(flags):
    return int.from_bytes(np.packbits(flags, bitorder="little").tobytes(), "little")

def pack_rows(flags):
    return [int.from_bytes(b.tobytes(), "little")
            for b in np.packbits(flags, axis=1, bitorder="little")]

@cache
def constraints(i, j):
    u, v = pp + i, mm + j
    return pack_rows((u + 2*v != 15) & (2*u + v != 15)), pack_rows(u != v)

@cache
def allowed_columns(eq):
    return mask([all(not (eq >> j & 1) or r[j] <= r[j+1] for j in range(6))
                 for r in rows])

@cache
def allowed_rows(last):
    return tuple(mask(rank[q] >= last) for q in range(3))

level = [((), (), (0,)*7)]
for d in range(7):
    filters = [constraints(1 + int(pi), int(mi))
               for pi, mi in zip(p[:3**d], m[:3**d])]
    nxt = []
    for ids, tags, cols in level:
        eq = sum(int(cols[j] == cols[j+1]) << j for j in range(6))
        last = int(rank[tags[-1], ids[-1]]) if ids else -1
        g0, g1, g2 = (b & allowed_columns(eq) for b in allowed_rows(last))
        words = np.zeros(1, dtype=np.uint16)
        f = np.zeros(1, dtype=np.uint8)
        for i, t in zip(ids, tags):
            r = R[i]
            words = np.concatenate((words, A[r, words], A[neg[r], words]))
            f = np.concatenate((f, (f+t)%3, (f+2*t)%3))
        for w, t, (Z, N) in zip(words.tolist(), f.tolist(), filters):
            z, n = Z[w], N[w]
            if t == 0:
                g0 &= z; g1 &= n; g2 &= n
            elif t == 1:
                g0 &= n; g1 &= n; g2 &= z
            else:
                g0 &= n; g1 &= z; g2 &= n
            if not (g0 or g1 or g2):
                break
        for t, bits in enumerate((g0, g1, g2)):
            while bits:
                bit = bits & -bits
                bits -= bit
                i = bit.bit_length() - 1
                nxt.append((ids+(i,), tags+(t,),
                            tuple(3*x+y for x, y in zip(cols, rows[i]))))
    level = nxt
    print("depth", d+1, "double-sorted tagged forms", len(level), flush=True)
    if d == 5:
        six = level
assert not level

# Record exactly which six-row forms are repetitions under this small
# permutation group; tags are carried with rows, never forgotten.
def orbit_key(ids, tags):
    types = tuple((int(typ[i]), t) for i, t in zip(ids, tags))
    groups = [tuple(j for j, _ in g)
              for _, g in groupby(enumerate(types), key=lambda x: x[1])]
    def signature(blocks):
        order = sum(blocks, ())
        return tuple(sorted(zip(*(rows[ids[j]] for j in order))))
    return types, min(signature(b) for b in product(*(permutations(g) for g in groups)))

orbits = Counter(orbit_key(ids, tags) for ids, tags, _ in six)
print("tagged orbits", len(orbits), "orbit multiplicities",
      sorted(Counter(orbits.values()).items()), flush=True)

def pair_profile(U):
    P = np.zeros((16,G), dtype=np.int32)
    P[0,0] = 1
    for g in U:
        old = P
        P = old.copy()
        P[1:] += 2*old[:-1][:, A[neg[g]]]
        P[2:] += old[:-2][:, A[g]]
    assert list(P.sum(axis=1)) == [comb(26,j) for j in range(16)]
    return P

results = {}
for ids, tags, _ in six:
    key = orbit_key(ids, tags)
    if key in results:
        continue
    U = [1,3,9,27,81,243,0] + [
        729*t + sum((-x % 3)*3**j for j,x in enumerate(rows[i][:6]))
        for i,t in zip(ids,tags)]
    P = pair_profile(U)
    h = 0
    for g in U:
        h = int(A[h,g])
    s = int(neg[A[h,729]])
    assert P[15,0] == P[13,neg[s]] == 0
    fixed = P[15,0] + P[13,neg[s]] + P[14,neg] + P[12,NA[s]]
    best, hits, zeros, tested = 10**9, 0, 0, 0
    for a,b in enumerate(A[s,neg].tolist()):
        if a >= b:
            continue
        N = fixed + P[14,neg[a]] + P[14,neg[b]] + P[13,NA[a]] + P[13,NA[b]]
        N[a] = N[b] = 10**9
        v = int(N.min())
        tested += 2*(G-2)
        zeros += 2*int(np.count_nonzero(N == 0))
        if v < best:
            best, hits = v, 0
            witness = (U, a, b, int(N.argmin()))
        if v == best:
            hits += 2*int(np.count_nonzero(N == v))
    results[key] = best, hits, zeros, tested, witness

minimum = min(v[0] for v in results.values())
for label, weights in [("tagged orbits", dict.fromkeys(orbits,1)),
                       ("double-sorted forms", orbits)]:
    hist = Counter()
    hits = zeros = tested = 0
    for k,w in weights.items():
        b,n,z,t,_ = results[k]
        hist[b] += w
        hits += w*n*(b == minimum)
        zeros += w*z
        tested += w*t
    print(label, "minimum histogram", sorted(hist.items()), "ordered cases", tested,
          "zero cases", zeros, "ordered minimizers", hits)
print("minimum and example", minimum, next(v[4] for v in results.values() if v[0] == minimum))
```
