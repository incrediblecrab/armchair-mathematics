```python
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def necklaces(n):
    a = [0] * (n + 1)
    def gen(t, p):
        if t > n:
            if n % p == 0:
                yield sum(a[i + 1] << i for i in range(n))
            return
        a[t] = a[t - p]
        yield from gen(t + 1, p)
        if a[t - p] == 0:
            a[t] = 1
            yield from gen(t + 1, t)
    yield from gen(1, 1)

def points(mask, n):
    return [i for i in range(n) if mask >> i & 1]

def run_gaps(b, n):
    start = next(i for i in range(n) if b >> i & 1 and not (b >> ((i-1) % n) & 1))
    lengths = []
    for j in range(n):
        bit = b >> ((start+j) % n) & 1
        if j == 0 or bit != prev:
            lengths.append(0)
        lengths[-1] += 1
        prev = bit
    return start, lengths[::2], lengths[1::2]

def shift_witnesses(coords, translates):
    # Entry m records exactly which translates avoid the omitted coordinates m.
    keep = [sum(1 << t for t, z in enumerate(translates) if not (z >> i & 1))
            for i in coords]
    w = [(1 << len(translates)) - 1]
    for s in keep:
        w += [v & s for v in w]
    return np.array(w[1:], dtype=np.uint32)

def matching(adj):
    return maximum_bipartite_matching(csr_matrix(adj), perm_type="column")

def hall_certificate(adj, mate):
    inverse = {int(q): r for r, q in enumerate(mate) if q >= 0}
    left = set(np.flatnonzero(mate < 0).tolist())
    todo, right = list(left), set()
    while todo:
        r = todo.pop()
        for q in np.flatnonzero(adj[r]).tolist():
            if q not in right:
                right.add(q)
                assert q in inverse
                if inverse[q] not in left:
                    left.add(inverse[q])
                    todo.append(inverse[q])
    assert right == set(np.flatnonzero(adj[sorted(left)].any(axis=0)).tolist())
    assert len(left) > len(right)
    return sorted(r+1 for r in left), sorted(q+1 for q in right)

def expand(m, coords):
    return sum(1 << p for j, p in enumerate(coords) if m >> j & 1)

def search():
    total, by_k, layer_failures = 0, Counter(), []
    for n in range(2, 19):
        full = (1 << n) - 1
        stats = Counter()
        for b in necklaces(n):
            if b in (0, full):
                continue
            b1 = ((b << 1) & full) | (b >> (n-1))
            u = b | b1
            x, y = points(u ^ b, n), points(u ^ b1, n)
            k = len(x)
            h = (1 << k) - 1
            assert len(y) == k
            translates = {((b << t) & full) | (b >> (n-t)) for t in range(n)}
            inside = sorted(z for z in translates if z & ~u == 0)
            wx, wy = shift_witnesses(x, inside), shift_witnesses(y, inside)
            adj = (wx[:, None] & wy[None, :]) == 0
            mate = matching(adj)
            nu = int(np.count_nonzero(mate >= 0))
            total += 1
            by_k[k] += 1
            stats["tested"] += 1
            if nu < h:
                L, N = hall_certificate(adj, mate)
                patterns = ([u] + [u ^ expand(r, x) for r in L] +
                            [u ^ expand(q, y) for q in range(1, h+1) if q not in set(N)])
                assert len(set(patterns)) == 1 + h + len(L) - len(N)
                assert all(any(z & ~(v & w) == 0 for z in inside)
                           for i, v in enumerate(patterns) for w in patterns[:i+1])
                scale = 1 << (n-u.bit_count())
                print("HALL DEFICIT", dict(n=n, B=points(b,n), start_runs_gaps=run_gaps(b,n),
                      X=x, Y=y, nu=nu, L=L, N=N, family_size=scale*len(patterns),
                      star_size=1 << (n-b.bit_count()), tested=total))
                return
            # Diagnose how often a perfect matching needs more than simple pairings.
            r = np.arange(1, h)
            if np.all(adj[r-1, (h ^ r)-1]) and adj[-1,-1]:
                stats["complement"] += 1
                continue
            sizes = np.array([m.bit_count() for m in range(1, h+1)])
            for j in range(1, k):
                block = adj[np.ix_(sizes == j, sizes == k-j)]
                if np.any(matching(block) < 0):
                    stats["full_only"] += 1
                    if len(layer_failures) < 12:
                        layer_failures.append((n, points(b,n), k, j, run_gaps(b,n)))
                    break
            else:
                stats["layer_repair"] += 1
        print("n", n, dict(stats), flush=True)
    print("NO DEFICIT; total", total, "by k", sorted(by_k.items()))
    print("examples where complementary-size layers failed:", layer_failures)

search()
```
