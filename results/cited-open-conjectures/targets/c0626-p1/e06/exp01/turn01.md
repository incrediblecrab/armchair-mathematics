```python
import base64, itertools, zlib
from functools import lru_cache
import numpy as np

def addition_table(r):
    T = np.zeros((1, 1), dtype=np.int16)
    for _ in range(r):
        blocks = [T + i * len(T) for i in range(3)]
        T = np.block([[blocks[(i+j) % 3] for j in range(3)] for i in range(3)])
    return T

G = addition_table(7)
neg = G.diagonal()
cores = set()

def two_triples(U):
    seq = U + U
    triples = []
    for i, j, k in itertools.combinations(range(24), 3):
        if G[seq[i], seq[j]] == neg[seq[k]]:
            m = (1 << i) | (1 << j) | (1 << k)
            if any(not (m & n) for n in triples):
                return True
            triples.append(m)
    return False

def bits(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

def classify(l):
    # l is the actual rank of (1, projected U), not a rank imposed on U.
    d = 12 - l
    T = G[:3**l, :3**l]
    digits = np.array(list(itertools.product(range(3), repeat=l)), dtype=np.int8)
    p = (digits == 1).sum(axis=1).astype(np.int8)
    m = (digits == 2).sum(axis=1).astype(np.int8)
    ids = np.flatnonzero((p + 2*m) % 3 == 2)
    cand = sorted((a, int(p[v]), int(m[v]), int(v)) for v in ids for a in range(3))
    V = np.array([x[3] for x in cand], dtype=np.int16)
    F = np.array([x[0] for x in cand], dtype=np.int8)
    D = digits[V]
    size = len(V)
    allbits = (1 << size) - 1
    adjacent_ok = [bits(D[:, i] <= D[:, i+1]) for i in range(l-1)]
    tied = [sum(1 << i for i in range(l-1) if row[i] == row[i+1]) for row in D]

    @lru_cache(None)
    def column_mask(ties):
        mask = allbits
        for i in range(l-1):
            if (ties >> i) & 1:
                mask &= adjacent_ok[i]
        return mask

    @lru_cache(None)
    def permitted(v, tailp, tailm, tag):
        w = T[v, V]
        pp, mm = p[w] + tailp, m[w] + tailm
        zero = (F + tag) % 3 == 0
        return bits(((pp != mm) | zero) &
                    (((pp + 2*mm != 15) & (2*pp + mm != 15)) | ~zero))

    prefix = [0] + [3**i for i in range(l-1)]
    extra = [sum(int(-row[j] % 3) * 3**(j-1) for j in range(1, l)) +
             729 * int(a) for row, a in zip(D, F)]
    layers = [0] * (d+1)
    raw = set()

    def visit(rows, ties, last, words):
        depth = len(rows)
        layers[depth] += 1
        if depth == d:
            raw.add(tuple(sorted(prefix + [extra[i] for i in rows])))
            return
        mask = column_mask(ties) & (allbits << last)
        vs, ps, ms, fs = words
        # The old coset already passed. The two new cosets are negatives,
        # and both tests are sign-invariant, so only coefficient +1 is needed.
        for v, a, b, f in zip(vs.tolist(), ps.tolist(), ms.tolist(), fs.tolist()):
            mask &= permitted(v, a+1, b, f)
            if not mask:
                return
        while mask:
            lb = mask & -mask
            i = lb.bit_length()-1
            mask ^= lb
            if depth+1 == d:
                newwords = None
            else:
                v, f = int(V[i]), int(F[i])
                newwords = (np.concatenate((vs, T[vs, v], T[vs, T[v,v]])),
                            np.concatenate((ps, ps+1, ps)),
                            np.concatenate((ms, ms, ms+1)),
                            np.concatenate((fs, (fs+f)%3, (fs+2*f)%3)))
            visit(rows+(i,), ties & tied[i], i, newwords)

    z = np.zeros(1, dtype=np.int8)
    visit((), (1 << (l-1))-1, 0, (z.astype(np.int16), z, z, z))
    kept = {u for u in raw if not two_triples(u)}
    cores.update(kept)
    print("projected_kernel_dim", d, "double_lex_layers", layers,
          "distinct_terminal_cores", len(raw), "without_two_disjoint_triples",
          len(kept), flush=True)
    permitted.cache_clear()

# Every systematic form has a representative in this traversal: sort rows
# by (tag,#1,#2), then minimize the remaining row-major digit array over
# tied row permutations and all prefix permutations. Its rows and columns
# are lexicographically ordered as required here.
for l in range(7, 0, -1):
    classify(l)

# Carry forward only survivor cores, in little-endian base-three coordinates.
raw = np.array(sorted(cores), dtype="<u2").reshape(-1, 12).tobytes()
print("core_count", len(cores))
print("CORE_PAYLOAD", base64.b85encode(zlib.compress(raw, 9)).decode())
```
