```python
import itertools
import math
from collections import Counter
import numpy as np

counts = [0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766,
          12486, 32973, 87811, 235381, 634847]
N = sum(counts)
lo = [sum(counts[:n]) for n in range(18)]
size = np.repeat(np.arange(18, dtype=np.int16), counts)
rem = np.full(N, -1, dtype=np.int32)
child = np.full(N, -1, dtype=np.int32)
groups = []
end = 1

# Remove the largest child of the root. The remaining rooted tree and
# the removed child uniquely determine the original rooted tree.
for n in range(2, 18):
    for k in range(1, n):
        r = n - k
        rs = np.arange(lo[r], lo[r] + counts[r], dtype=np.int32)
        ws = np.arange(lo[k], lo[k] + counts[k], dtype=np.int32)
        i, j = np.nonzero(child[rs, None] <= ws[None, :])
        start = end
        end += len(i)
        rem[start:end], child[start:end] = rs[i], ws[j]
        if end > start:
            groups.append((start, end, r, k))
    assert end == lo[n] + counts[n]
assert end == N == 1011311
del rs, ws, i, j

def graph(blocks):
    adj = []
    def link(u, v):
        adj[u].append(v)
        adj[v].append(u)
    def plant(t):
        v = len(adj)
        adj.append([])
        while t:
            link(v, plant(int(child[t])))
            t = int(rem[t])
        return v
    roots = [plant(int(t)) for t in blocks]
    for u, v in zip(roots, roots[1:]):
        link(u, v)
    return adj

def edges(g):
    return [(u, v) for u, nbr in enumerate(g) for v in nbr if u < v]

def code(g, v, parent=-1):
    return "(" + "".join(sorted(code(g, w, v) for w in g[v] if w != parent)) + ")"

def canonical(g):
    return min(code(g, v) for v in range(len(g)))

def inclusion_exclusion(g, h, p):
    es = edges(g)
    ans = 0
    for mask in range(1 << len(es)):
        comp = list(range(len(g)))
        for j, (u, v) in enumerate(es):
            if mask >> j & 1:
                a, b = comp[u], comp[v]
                comp = [a if x == b else x for x in comp]
        term = math.prod(h[k] for k in Counter(comp).values())
        ans += (-1 if mask.bit_count() & 1 else 1) * term
    return ans % p

U = np.uint64
def joins(q, p):
    h = [0] + [pow((1 - pow(q, k, p)) % p, -1, p) for k in range(1, 45)]
    D44 = math.prod(1 - pow(q, k, p) for k in range(1, 45)) % p
    assert D44 and 17 * p**2 < 2**64
    H = np.array(h, dtype=U)
    F = np.zeros((N, 17), dtype=np.uint32)  # column i is [z^(i+1)]F
    S = np.empty(N, dtype=np.uint32)
    F[0, 0], S[0] = 1, h[1]
    for start, stop, r, k in groups:
        n = r + k
        for s in range(start, stop, 4096):
            e = min(s + 4096, stop)
            R, W = rem[s:e], child[s:e]
            x = F[R, :r].astype(U)
            y = np.empty((e-s, k+1), dtype=U)
            y[:, 0] = S[W]
            y[:, 1:] = p - F[W, :k].astype(U)
            if x.shape[1] > y.shape[1]:
                x, y = y, x
            v = np.zeros((e-s, n), dtype=U)
            for i in range(x.shape[1]):
                v[:, i:i+y.shape[1]] += x[:, i:i+1] * y
            v %= p
            F[s:e, :n] = v
            S[s:e] = (v @ H[1:n+1]) % p

    # J(A,B) is linear in F_A; precompute its weights for each small B.
    W = np.empty((17, 17), dtype=U)
    for i in range(1, 18):
        for b in range(17):
            W[i-1, b] = (h[i]*int(S[b]) - sum(
                h[i+j]*int(F[b, j-1]) for j in range(1, int(size[b])+1))) % p
    J = np.empty((17, N), dtype=np.uint32)
    for n in range(1, 18):
        stop = lo[n] + counts[n]
        for s in range(lo[n], stop, 4096):
            e = min(s + 4096, stop)
            J[:, s:e] = ((F[s:e, :n].astype(U) @ W[:n]) % p).T
    assert np.array_equal(J[:, :17], J[:, :17].T)
    for a, b in [(0, 0), (1, 2), (3, 5), (8, 14), (12, 16)]:
        assert int(J[b, a]) == inclusion_exclusion(graph((a, b)), h, p)
    print("q,p,D44,zero joins by endpoint:", q, p, D44,
          np.count_nonzero(J == 0, axis=1).tolist(), flush=True)
    return J

def inverses(x, p):
    # Batch inversion of nonzero entries. Zero entries are handled separately.
    n = 1 << (len(x)-1).bit_length()
    y = np.ones(n, dtype=U)
    y[:len(x)] = x
    y[y == 0] = 1
    levels = []
    while len(y) > 1:
        levels.append(y)
        y = y[::2] * y[1::2] % p
    inv = np.array([pow(int(y[0]), -1, p)], dtype=U)
    for y in reversed(levels):
        v = np.empty_like(y)
        v[::2] = inv * y[1::2] % p
        v[1::2] = inv * y[::2] % p
        inv = v
    return inv[:len(x)]

def first_filter(J, p):
    ties = {}
    for c in range(1, 17):
        den = J[c]
        inv = inverses(den, p)
        bad = np.flatnonzero(den == 0)
        for b in range(c):
            key = (inv * J[b] % p).astype(np.uint32)
            key[bad] = p  # all infinite ratios have zero mutual determinant
            ix = np.argsort(key, kind="stable").astype(np.int32)
            key = key[ix]
            left, right = [], []
            gap = 1
            hit = np.flatnonzero(key[:-1] == key[1:])
            while len(hit):
                left.append(ix[hit])
                right.append(ix[hit+gap])
                gap += 1
                hit = hit[hit + gap < N]
                hit = hit[key[hit] == key[hit+gap]]
            # A (0,0) row also has zero determinant against EVERY finite row.
            for a in bad[J[b, bad] == 0]:
                good = np.flatnonzero(den).astype(np.int32)
                left.append(np.full(len(good), a, dtype=np.int32))
                right.append(good)
            ties[b, c] = tuple(np.concatenate(v) if v else np.empty(0, np.int32)
                               for v in (left, right))
    return ties

pa, pb = 998244353, 167772161
ties = first_filter(joins(3, pa), pa)
J = joins(7, pb)
nt = [len(v[0]) for v in ties.values()]
assert len(nt) == 136
print("hosts, endpoint pairs, total swaps with distinct hosts:",
      N, len(nt), len(nt)*math.comb(N, 2))
print("first-field tied pairs: total, min/max per endpoint pair:",
      sum(nt), min(nt), max(nt))

prod, same_order, survivors, isomorphic = 1, 0, 0, 0
example = None
for (b, c), (a, d) in ties.items():
    u = J[b, a].astype(U)*J[c, d] % pb
    v = J[c, a].astype(U)*J[b, d] % pb
    det = (u + pb - v) % pb
    same_order += int(np.count_nonzero(size[a] == size[d]))
    for x in det[det != 0]:
        prod = prod*int(x) % pb
    n = size[a] + size[d] + size[b] + size[c]
    if np.any(det != 0):
        i = int(np.argmax(np.where(det != 0, n, -1)))
        if example is None or n[i] > example[0]:
            example = (int(n[i]), (b, int(a[i]), int(d[i]), c), int(det[i]))
    for i in np.flatnonzero(det == 0):
        survivors += 1
        g = graph((b, a[i], d[i], c))
        f = graph((c, a[i], d[i], b))
        if canonical(g) == canonical(f):
            isomorphic += 1
        else:
            print("NONISOMORPHIC SURVIVOR; n, edges before, edges after:",
                  len(g), edges(g), edges(f), flush=True)

print("first-field ties with same-order hosts:", same_order)
print("second-field product of squared nonzero determinants:", prod**2 % pb)
print("two-field survivors, isomorphic, nonisomorphic:",
      survivors, isomorphic, survivors-isomorphic)
if example:
    n, blocks, delta = example
    print("split example: order, rooted codes in B-A-D-C order, det(a), det(b):",
          n, [code(graph((t,)), 0) for t in blocks], 0, delta)
```
