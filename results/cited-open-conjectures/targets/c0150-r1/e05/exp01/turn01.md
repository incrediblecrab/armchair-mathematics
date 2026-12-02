```python
import numpy as np
from bisect import bisect_right
from collections import Counter
from functools import cache
from itertools import combinations

p = 998244353
N = 19
counts = [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486,
          32973, 87811, 235381, 634847, 1721159, 4688676]
off = [0, 0, 1]
starts = [None, None]

# Remove the largest child U from the root, leaving a rooted tree R.
# Within each order, sort first by U's ID and then by R's ID.
for n in range(2, N + 1):
    a = np.empty(off[n] + 1, dtype=np.int32)
    a[0] = off[n]
    for k in range(1, n):
        lo, hi = off[k:k+2]
        m = n - k
        if k >= m:
            a[lo+1:hi+1] = off[m+1] - off[m]
        else:
            a[lo+1:hi+1] = starts[m][lo+1:hi+1] - off[m]
    np.cumsum(a, dtype=np.int32, out=a)
    starts.append(a)
    off.append(int(a[-1]))
assert list(np.diff(off[1:])) == counts
O = np.array(off, dtype=np.int32)
total = off[-1]
print("rooted counts", counts, "pooled", total, "pairs", total*(total-1)//2, flush=True)

def moments(q):
    return [0] + [pow((1-pow(q, j, p)) % p, -1, p) for j in range(1, 2*N+2)]

def weights(n, w):
    # B has degree <= n and no constant term. Recover L(B) and
    # L((w[1]-z)B) as linear combinations of B(1),...,B(n).
    a = [[pow(h, j, p) for h in range(1, n+1)]
         + [w[j], (w[1]*w[j]-w[j+1]) % p] for j in range(1, n+1)]
    for i in range(n):
        k = next(k for k in range(i, n) if a[k][i])
        a[i], a[k] = a[k], a[i]
        t = pow(a[i][i], -1, p)
        a[i] = [x*t % p for x in a[i]]
        for k in range(n):
            if k != i:
                t = a[k][i]
                a[k] = [(x-t*y) % p for x, y in zip(a[k], a[i])]
    return np.array([row[-2:] for row in a], dtype=np.uint64)

def evaluate(q):
    w = moments(q)
    S, E = (np.empty(total, dtype=np.uint32) for _ in range(2))
    B = np.empty((off[N-1], N), dtype=np.uint32)
    B[0] = np.arange(1, N+1)
    S[0], E[0] = w[1], (w[1]**2-w[2]) % p

    def multiply(left, u, child):
        return left * (S[u].astype(np.uint64)[:, None] + np.uint64(p) - child) % p

    def values(k, ids):
        if k < N-1:
            return B[ids]
        # An order-18 input is needed only for order 19; reconstruct on demand.
        u = np.searchsorted(starts[k], ids, side="right") - 1
        sizes = np.searchsorted(O[1:], u.astype(np.int32), side="right")
        r = O[k-sizes] + ids - starts[k][u]
        return multiply(B[r], u, B[u])

    for n in range(2, N+1):
        W = weights(n, w)
        for k in range(1, n):
            lo, hi = off[k:k+2]
            g = starts[n][lo:hi+1]
            for x in range(int(g[0]), int(g[-1]), 8192):
                y = min(x+8192, int(g[-1]))
                ids = np.arange(x, y, dtype=np.int32)
                u = lo + np.searchsorted(g, ids, side="right") - 1
                r = off[n-k] + ids - starts[n][u]
                b = multiply(values(n-k, r), u, values(k, u))
                if n < N-1:
                    B[x:y] = b
                # Each partial dot product has at most ten terms: no uint64 overflow.
                mid = min(n, 10)
                ans = (b[:, :mid] @ W[:mid]) % p
                if mid < n:
                    ans = (ans + (b[:, mid:n] @ W[mid:]) % p) % p
                S[x:y], E[x:y] = ans.T
        unary = int(starts[n][off[n-1]])
        assert np.array_equal(S[unary:off[n+1]], E[off[n-1]:off[n]])
    return S, E

S, E = evaluate(3)
zero3 = np.flatnonzero(S == 0)
keys = np.empty(total, dtype=np.uint32)
for lo in range(0, total, 65536):
    hi = min(lo+65536, total)
    v = np.ones(65536, dtype=np.uint64)
    v[:hi-lo] = S[lo:hi]
    v[v == 0] = 1
    levels = [v]
    while len(v) > 1:
        v = v[::2]*v[1::2] % p
        levels.append(v)
    inv = np.array([pow(int(v[0]), -1, p)], dtype=np.uint64)
    for v in reversed(levels[:-1]):
        nxt = np.empty_like(v)
        nxt[::2], nxt[1::2] = inv*v[1::2] % p, inv*v[::2] % p
        inv = nxt
    keys[lo:hi] = E[lo:hi]*inv[:hi-lo] % p
keys[zero3] = p

idx = np.argsort(keys)
ordered = keys[idx]
eq = np.flatnonzero((ordered[1:] == ordered[:-1]) & (ordered[1:] != p))
groups = np.split(eq, np.flatnonzero(np.diff(eq) != 1)+1) if len(eq) else []
hist = Counter()
pairs = []
for g in groups:
    members = idx[g[0]:g[-1]+2].tolist()
    hist[len(members)] += 1
    pairs.extend(combinations(members, 2))
hist[1] = total - len(zero3) - sum(k*v for k, v in hist.items())
print("q=3 finite bucket sizes:multiplicities", sorted(hist.items()),
      "finite tied pairs", len(pairs), "zero denominators", zero3.tolist(), flush=True)
del idx, ordered, groups, eq, keys

S2, E2 = evaluate(243)
extra = evaluate(5) if len(zero3) or np.any(S2 == 0) else None
print("q=243 zero denominators", int(np.count_nonzero(S2 == 0)),
      "all moment denominators checked through", 2*N+1, flush=True)

@cache
def tree(i):
    if i == 0:
        return ()
    n = bisect_right(off, i)-1
    u = int(starts[n].searchsorted(np.int32(i), side="right"))-1
    r = off[n-(bisect_right(off, u)-1)] + i - int(starts[n][u])
    return tree(r) + (tree(u),)

def rooted_code(t):
    return "(" + "".join(sorted(map(rooted_code, t))) + ")"

def free_code(t):
    adj = []
    def build(branches, parent):
        v = len(adj)
        adj.append([])
        if parent >= 0:
            adj[parent].append(v)
            adj[v].append(parent)
        for b in branches:
            build(b, v)
    build(t, -1)
    def code(v, par):
        return "(" + "".join(sorted(code(w, v) for w in adj[v] if w != par)) + ")"
    return min(code(v, -1) for v in range(len(adj)))

stats = Counter()
delta243 = 1
example = None
def refine(i, j):
    global delta243, example
    stats["q3_tied_pairs"] += 1
    ni, nj = bisect_right(off, i)-1, bisect_right(off, j)-1
    stats["q3_cross_order"] += (ni != nj)
    d = (int(E2[i])*int(S2[j]) - int(S2[i])*int(E2[j])) % p
    delta243 = delta243*d*d % p
    singular = not (S[i] and S[j] and S2[i] and S2[j])
    d5 = None
    if singular:
        s5, e5 = extra
        d5 = (int(e5[i])*int(s5[j]) - int(s5[i])*int(e5[j])) % p
        stats["extra_cross_products"] += 1
    if d:
        if ni != nj and (example is None or ni+nj < example[0]):
            example = (ni+nj, i, j, d)
        return
    stats["q243_tied_pairs"] += 1
    if d5:
        return
    a, b = tree(i), tree(j)
    ca, cb = free_code(a+(b, ())), free_code(a+(b+((),),))
    stats["isomorphic" if ca == cb else "needs_exact_numerators"] += 1
    if ca != cb:
        print("EXACT CHECK NEEDED: rooted A,B; unrooted T_A,T_B",
              rooted_code(a), rooted_code(b), ca, cb, flush=True)

for i, j in pairs:
    refine(i, j)
# (nonzero:0) ties at 3 only with zero denominators; (0:0) ties with everyone.
for t, ii in enumerate(zero3):
    i = int(ii)
    for jj in zero3[t+1:]:
        refine(i, int(jj))
    if E[i] == 0:
        for jj in np.flatnonzero(S != 0):
            refine(i, int(jj))

print("results", dict(stats), "product of squared q=243 cross-differences", delta243)
if example:
    _, i, j, d = example
    print("cross-order example: root codes", rooted_code(tree(i)), rooted_code(tree(j)))
    print("q=3 (S_A,E_A,S_B,E_B)", tuple(map(int, (S[i], E[i], S[j], E[j]))))
    print("q=243 (S_A,E_A,S_B,E_B)", tuple(map(int, (S2[i], E2[i], S2[j], E2[j]))),
          "E_A*S_B-S_A*E_B", d)
```
