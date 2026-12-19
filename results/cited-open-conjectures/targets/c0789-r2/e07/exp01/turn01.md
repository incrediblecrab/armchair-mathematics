```python
import numpy as np

s = 15
u = np.arange(13)
squares = {t*t % 13 for t in range(1, 13)}
rr, cc = np.where(~np.eye(s, dtype=bool))
params, arrays, seen = [], [], set()
seeds = prolongations = 0

for a in range(2, 13):
    for b in range(2, 13):
        f = np.array([t*(a if t in squares else b) % 13 for t in u])
        if a == b or len(set(f)) != 13 or len(set((f-u) % 13)) != 13:
            continue
        seeds += 1
        L = (u[:, None] + f[(u[None, :] - u[:, None]) % 13]) % 13
        for d in range(1, 13):
            z = (u+d) % 13
            old = L[u, z]
            T = np.empty((14, 14), dtype=int)
            T[:13, :13] = L
            T[u, z] = T[13, 13] = 13
            T[u, 13] = T[13, z] = old
            assert np.array_equal(T.diagonal(), np.arange(14))
            assert (np.sort(T, axis=1) == np.arange(14)).all()
            assert (np.sort(T, axis=0) == np.arange(14)[:, None]).all()
            prolongations += 1
            for swap in range(14):  # 13 means no swap
                lab = np.arange(1, 15)  # zero-based coordinates, pivot 0
                lab[[13, swap]] = lab[[swap, 13]]
                A = np.zeros((s, s), dtype=np.uint8)
                A[0, lab] = lab+1  # symbols use paper labels 1,...,15
                A[np.ix_(lab, lab)] = lab[T]+1
                np.fill_diagonal(A, 16)  # blank; never compared
                key = A.tobytes()
                if key not in seen:
                    seen.add(key)
                    arrays.append(A)
                    params.append((a, b, d, swap))

base = np.stack(arrays)
N = len(base)
print("seeds, prolongations, parameter tuples, distinct arrays per position:",
      seeds, prolongations, 14*prolongations, N, flush=True)

def at_gap(g):
    lut = np.array([0] + [1+(j+g) % s for j in range(s)] + [16], dtype=np.uint8)
    return np.ascontiguousarray(lut[np.roll(base, (g, g), axis=(1, 2))[:, rr, cc]])

def members(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length()-1
        bits ^= low

left = at_gap(0)
full = (1 << N)-1
edges = {}
for g in range(1, 8):
    right = at_gap(g)
    k = 1+g  # paper positions are 1 and k
    by_symbol = [
        [int.from_bytes(row, "little") for row in
         np.packbits((right == b).T, axis=1, bitorder="little")]
        for b in range(16)
    ]
    by_cell = list(zip(*by_symbol))
    allowed = np.zeros(256, dtype=np.int16)
    for a in range(16):
        for b in range(16):
            if a != 1 and b != k and a != b and (a, b) != (k, 1):
                allowed[16*a+b] = 1
    assert allowed.sum() == len(rr) == 210

    forward, backward = [0]*N, [0]*N
    no_equal = no_forbidden = compatible = 0
    best, witness = -1, None
    for i, row in enumerate(left):
        bad = 0
        for c, a in enumerate(row.tolist()):
            bad |= by_cell[c][a]
        ok = full ^ bad
        no_equal += ok.bit_count()
        if not ok:
            continue
        for c in np.flatnonzero(row == k):
            ok &= ~by_symbol[1][c]
        no_forbidden += ok.bit_count()
        first = 16*row.astype(np.int16)
        for j in members(ok):
            codes = first + right[j]
            hist = np.bincount(codes, minlength=256)
            distinct = np.count_nonzero(hist)
            if distinct > best:
                best = distinct
                repeated = np.flatnonzero(hist > 1)
                duplicate = None
                if repeated.size:
                    code = int(repeated[0])
                    cells = np.flatnonzero(codes == code)[:2]
                    duplicate = (divmod(code, 16),
                                 [(int(rr[t])+1, int(cc[t])+1) for t in cells])
                witness = (params[i], params[j], duplicate)
            if np.array_equal(hist, allowed):
                forward[i] |= 1 << j
                backward[j] |= 1 << i
                compatible += 1
    edges[g], edges[s-g] = forward, backward
    print("gap, tested, no equal, no forbidden, exact, max distinct among no-forbidden:",
          g, N*N, no_equal, no_forbidden, compatible, best if best >= 0 else None,
          flush=True)
    if g == 1:
        print("gap-1 best witness (left, right, repeated pair and cells):", witness, flush=True)

def clique(domains, chosen):
    if not domains:
        return chosen
    p = min(domains, key=lambda x: domains[x].bit_count())
    for i in members(domains[p]):
        rest = {q: mask & edges[(q-p) % s][i]
                for q, mask in domains.items() if q != p}
        if all(rest.values()):
            found = clique(rest, {**chosen, p: i})
            if found is not None:
                return found
    return None

empty = [g for g in range(1, 8) if not any(edges[g])]
print("empty undirected gaps:", empty)
solution = None if empty else clique(dict.fromkeys(range(s), full), {})
if solution is None:
    print("No 15-clique in this family.")
else:
    F = np.vstack([rr+1] + [at_gap(p)[solution[p]] for p in range(s)])
    cols = [[*range(16)], [*range(16, 32)]]
    for i in range(16):
        for j in range(16):
            if i != j:
                cols.append([i, 16+j, *(32+np.flatnonzero(F[i] == j))])
    A = np.zeros((242, 242), dtype=np.int32)
    for c, points in enumerate(cols):
        A[points, c] = 1
    I = np.eye(242, dtype=np.int32)
    P = 15*I + 1 - A @ A.T
    assert (A.sum(axis=0) == 16).all() and (A.sum(axis=1) == 16).all()
    assert ((P == 0) | (P == 1)).all() and not P.diagonal().any()
    assert np.array_equal(P @ P, I) and (P.sum(axis=1) == 1).all()
    print("CERTIFIED s=15; (a,b,d,swap) in paper position order:",
          [params[solution[p]] for p in range(s)])
```
