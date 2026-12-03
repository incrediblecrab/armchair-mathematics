```python
from functools import lru_cache
from itertools import product, zip_longest
import numpy as np

# F64 = F2[t]/(t^6+t+1). Embed F4 to test polynomial identities
# at more points than the degree, without using randomized fingerprints.
def mul64(a, b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        a = (a << 1) ^ (0x43 if a & 32 else 0)
        b >>= 1
    return v

M = np.array([[mul64(a, b) for b in range(64)] for a in range(64)], dtype=np.uint8)
assert np.all(np.sort(M[1:, 1:], axis=1) == np.arange(1, 64))
omega = next(x for x in range(2, 64) if int(M[x, x]) == (x ^ 1))
embed = np.array([0, 1, omega, omega ^ 1], dtype=np.uint8)

def evaluations(words, points):
    weights = embed[words].T
    one = np.ones(len(words), dtype=np.uint8)
    zero = np.zeros_like(one)
    out = []
    for z in points:
        a, b, c, d = one, zero, zero, one
        for w in weights:
            a, b, c, d = M[z, a] ^ b, M[w, a], M[z, c] ^ d, M[w, c]
        out.append(np.stack((a, b, c, d), axis=-1))
    return out

def trace_product(L, R):
    return (M[L[..., 0], R[..., 0]] ^ M[L[..., 1], R[..., 2]] ^
            M[L[..., 2], R[..., 1]] ^ M[L[..., 3], R[..., 3]])

def join(L, R):
    n = L.shape[1] + R.shape[1]
    points = range(2, n + 3)
    lm, rm = evaluations(L, points), evaluations(R, points)
    targets = []
    for z in points:
        v = 1
        for _ in range(n):
            v = mul64(v, z)
        targets.append(v)

    # The coefficient of z^(n-2) is the XOR of all the weights.
    ls = np.bitwise_xor.reduce(L, axis=1)
    rs = np.bitwise_xor.reduce(R, axis=1)
    hits = []
    for t in range(4):
        left, right = np.flatnonzero(ls == t), np.flatnonzero(rs == t)
        for start in range(0, len(left), 64):
            block = left[start:start + 64]
            u, v = np.nonzero(trace_product(lm[0][block, None, :],
                                             rm[0][None, right, :]) == targets[0])
            i, j = block[u], right[v]
            for k in range(1, n + 1):
                if not i.size:
                    break
                keep = trace_product(lm[k][i], rm[k][j]) == targets[k]
                i, j = i[keep], j[keep]
            hits.extend(zip(i.tolist(), j.tolist()))
    hits.sort()
    return np.array(hits, dtype=np.intp).reshape(-1, 2).T

@lru_cache(None)
def half(n, fixed):
    tail = (1,) if fixed else ()
    return np.array([w + tail for w in product((1, 2, 3), repeat=n-len(tail))],
                    dtype=np.uint8)

@lru_cache(None)
def seeds(n, fixed):
    L, R = half(n // 2, False), half(n - n // 2, fixed)
    i, j = join(L, R)
    return np.concatenate((L[i], R[j]), axis=1)

F = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
inv = (0, 1, 3, 2)

def trace_coefficients(word):
    def add(a, b):
        return [x ^ y for x, y in zip_longest(a, b, fillvalue=0)]
    a, b, c, d = [1], [], [], [1]
    for w in word:
        a, b, c, d = (add([0] + a, b), [F[w][x] for x in a],
                      add([0] + c, d), [F[w][x] for x in c])
    return {i: x for i, x in enumerate(add(a, d)) if x}

def verify82(word, k):
    w = [1]
    for x in word[:-1]:
        w.append(inv[F[x][w[-1]]])
    h = inv[F[word[-1]][F[w[-1]][w[0]]]]
    increments = w + [F[h if j % 2 == 0 else inv[h]][x] for j, x in enumerate(w)]
    assert len(increments) == 82 and 0 not in increments
    zero = (0,) * (k + 1)
    L = R = zero
    edges = []
    for j, x in enumerate(increments):
        if j % 2 == 0:
            l = [L[0] ^ x] + [0] * k
            for i in range(2, k + 1):
                l[i] = R[i] ^ (F[R[0]][l[i-2]] if i % 4 >= 2 else F[l[0]][R[i-2]])
                if i == 2:
                    l[1] = l[2]
            L = tuple(l)
        else:
            r = [R[0] ^ x] + [0] * k
            for i in range(2, k + 1):
                r[i] = L[i] ^ (F[r[0]][L[i-2]] if i % 4 >= 2 else F[L[0]][r[i-2]])
            R = tuple(r)
        edges.append((L, R))
    closed = (L, R) == (zero, zero)
    nl = len({l for l, r in edges})
    nr = len({r for l, r in edges})
    ne = len(set(edges))
    assert all(l[1] == l[2] and r[1] == 0 for l, r in edges)
    bad = sum((l[i] ^ r[i]) != (F[r[0]][l[i-2]] if i % 4 >= 2 else F[l[0]][r[i-2]])
              for l, r in edges for i in range(2, k + 1))
    assert (closed, nl, nr, ne, bad) == (True, 41, 41, 82, 0)
    return h, closed, nl, nr, ne, bad, len(edges) * (k - 1)

def digits(word):
    return ''.join(map(str, word))

for r, b in ((6, 5), (11, 2), (13, 4), (8, 11), (5, 12), (11, 10), (17, 8)):
    Bs, As = seeds(r, True), seeds(b, False)
    ii, jj = join(Bs, As)
    print(f"(r,b)={(r,b)} B={len(Bs)} A={len(As)} ordered_pairs={len(Bs)*len(As)} hits={len(ii)}",
          flush=True)
    e, rem = divmod(41 - r, b)
    assert rem == 0 and (e & (e + 1)) == 0
    for idx, (i, j) in enumerate(zip(ii, jj)):
        B, A = list(map(int, Bs[i])), list(map(int, As[j]))
        word = B + A * e
        for u in (B, A, B + A, word):
            assert trace_coefficients(u) == {len(u): 1}
        checks = [verify82(word, k) for k in (77, 78)]
        if idx < 12:
            print(" B:", digits(B), "A:", digits(A), "copies:", e,
                  "checks (h,closed,L,R,E,bad,total):", checks, flush=True)
    if len(ii):
        print(" verified both dimensions for all", len(ii), "hits", flush=True)
```
