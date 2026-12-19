```python
import itertools
import math
import time
import numpy as np

start = time.monotonic()
n = 625
I = np.arange(n, dtype=np.int32)
w = np.array([1, 5, 25, 125], dtype=np.int32)
v = (I[:, None] // w) % 5
# sub[j][p,t] encodes t-j*p. In particular sub[4] is addition.
sub = [None] + [((v[None, :, :] - j*v[:, None, :]) % 5) @ w
                for j in range(1, 5)]
add = sub[4]
bary = np.column_stack(((1-v.sum(axis=1)) % 5, v))
sym = np.stack([(bary[:, perm[1:]] @ w) for perm in
                itertools.permutations(range(5))]).astype(np.int32)
assert all(np.array_equal(np.sort(s), I) for s in sym)

def burnside():
    ans = np.zeros(5, dtype=np.int64)
    for s in sym:
        seen = set()
        f = [1, 0, 0, 0, 0]
        for x in range(n):
            if x in seen:
                continue
            d = 0
            while x not in seen:
                seen.add(x)
                x = int(s[x])
                d += 1
            for k in range(d, 5):
                f[k] += f[k-d]
        ans += f
    assert np.all(ans % len(sym) == 0)
    return ans // len(sym)

orbits = burnside()
print("unordered triple-site multiset orbits, sizes 0..4:", orbits.tolist(),
      flush=True)

# Canonical unordered pairs; repetitions are included at every depth.
cp = np.full((n, n), n*n, dtype=np.int32)
for s in sym:
    u, z = s[:, None], s[None, :]
    np.minimum(cp, np.minimum(u, z)*n + np.maximum(u, z), out=cp)
pairs = np.argwhere(cp == I[:, None]*n + I)
assert len(pairs) == orbits[2]

def canonical_children(parent, P):
    if not len(P):
        return P
    # Insert each transformed child into its sorted transformed parent.
    prev = np.sort(sym[:, parent], axis=1)
    carry = sym[:, P]
    key = np.zeros(carry.shape, dtype=np.int64)
    for col in prev.T:
        z = col[:, None]
        key = key*n + np.minimum(carry, z)
        carry = np.maximum(carry, z)
    key = key*n + carry
    k = 0
    for z in parent:
        k = k*n + int(z)
    return P[key.min(axis=0) == k*n + P.astype(np.int64)]

L = np.arange(19)[:, None]
digit_sum = v.sum(axis=1)[None, :]
base = (L < digit_sum) | (L > digit_sum+4)

def extend(M, p, lo):
    # Only rows lo..18 are read later.
    R = np.empty_like(M)
    R[lo:] = M[lo:]
    for j in (1, 2, 3):
        R[lo:] &= M[lo-j:19-j, sub[j][p]]
    return R

def possible(M, P):
    # Keep only children with a hole in EACH of layers 16,17,18.
    for ell in sorted((16, 17, 18), key=lambda k: np.count_nonzero(M[k])):
        T = np.flatnonzero(M[ell])
        if not len(T) or not len(P):
            return P[:0]
        H = M[ell-1][sub[1][P[:, None], T]]
        for j in (2, 3):
            H &= M[ell-j][sub[j][P[:, None], T]]
        P = P[H.any(axis=1)]
    return P

def witness(M):
    E, C, B = (np.flatnonzero(M[k]) for k in (16, 17, 18))
    if not (len(B) and len(C) and len(E)):
        return None
    cc = add[C[:, None], C]
    seen = np.zeros(n, dtype=bool)
    seen[cc] = True
    be = add[B[:, None], E]
    hit = np.flatnonzero(seen[be])
    if not len(hit):
        return None
    i, j = divmod(int(hit[0]), len(E))
    k, h = divmod(int(np.flatnonzero(cc == be[i, j])[0]), len(C))
    b = B[i]
    x, y = sub[1][C[k], b], sub[1][C[h], b]
    assert sub[1][y, sub[1][x, b]] == E[j]
    return int(b), int(x), int(y)

def indexed(triples, singles, b):
    D = np.zeros((19, n), dtype=np.int64)
    D[0, 0] = 1
    terms = [p for p in (0, 1, 5, 25, 125) for _ in range(4)]
    terms += [p for p in triples for _ in range(3)] + list(singles)
    for p in terms:
        D[1:] += D[:-1, sub[1][p]]
    assert D[18].sum() == math.comb(34, 18)
    return int(D[18, b])

def run():
    # A canonical sorted multiset has canonical sorted prefixes: a smaller
    # image of a prefix would also make the sorted full multiset smaller.
    first = {}
    n3 = n3layers = n3relation = n4layers = 0
    for idx, (a, b) in enumerate(pairs):
        a, b = int(a), int(b)
        if a not in first:
            first[a] = extend(base, a, 7)
        M2 = extend(first[a], b, 10)
        pairkey = a*n+b
        P = I[(I >= b) & (cp[a] >= pairkey) & (cp[b] >= pairkey)]
        P = canonical_children((a, b), P)
        n3 += len(P)
        P = possible(M2, P)
        n3layers += len(P)
        for p in P:
            p = int(p)
            M3 = extend(M2, p, 13)
            # Extra triples can only shrink hole sets, so an empty singleton
            # obstruction here also excludes all descendants.
            if witness(M3) is None:
                continue
            n3relation += 1
            Q = I[(I >= p) & (cp[a] >= pairkey) & (cp[b] >= pairkey)
                  & (cp[p] >= pairkey)]
            Q = canonical_children((a, b, p), possible(M3, Q))
            n4layers += len(Q)
            for q in Q:
                q = int(q)
                hit = witness(extend(M3, q, 16))
                if hit is not None:
                    t, x, y = hit
                    tr = (a, b, p, q)
                    count = indexed(tr, (x, y), t)
                    assert count == 0
                    print("QUOTIENT MISS: triple positions", v[list(tr)].tolist(),
                          "singletons", v[[x, y]].tolist(), "target", v[t].tolist(),
                          "indexed N18 =", count, flush=True)
                    return
        if (idx+1) % 400 == 0:
            print("pairs processed", idx+1, "/", len(pairs),
                  "counters", (n3, n3layers, n3relation, n4layers),
                  "seconds", round(time.monotonic()-start, 1), flush=True)
    assert n3 == orbits[3]
    print("EXHAUSTED; canonical three-triple parents:", n3,
          "; holes in all three layers:", n3layers,
          "; singleton obstruction before fourth triple:", n3relation,
          "; canonical children of those parents retaining all three layers:", n4layers,
          "; four-triple placements with singleton obstruction: 0", flush=True)

print("all extras at zero, target zero, exact indexed N18:",
      indexed((0, 0, 0, 0), (0, 0), 0), flush=True)
run()
```
