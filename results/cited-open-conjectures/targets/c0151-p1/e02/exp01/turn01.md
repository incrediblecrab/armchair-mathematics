```python
from itertools import combinations
from fractions import Fraction
from math import isqrt
from collections import Counter
import numpy as np

L = 11
A = np.array([[int(3 <= (i-j) % L <= 8) for j in range(L)]
              for i in range(L)], dtype=np.int64)
V = frozenset(range(L))
arcs = [frozenset((i+j) % L for j in range(k))
        for k in (2, 3, 1) for i in range(L)]
edges = [(i, j) for i, j in combinations(V, 2) if A[i, j]]
triangles = [t for t in combinations(V, 3)
             if all(A[i, j] for i, j in combinations(t, 2))]
assert len(edges) == 33 and not any(
    all(A[i, j] for i, j in combinations(t, 2)) for t in combinations(V, 4))

def bipartite(S):
    color = {}
    for i in S:
        if i in color:
            continue
        color[i] = 0
        stack = [i]
        while stack:
            u = stack.pop()
            for v in S:
                if not A[u, v]:
                    continue
                if v not in color:
                    color[v] = 1-color[u]
                    stack.append(v)
                elif color[v] == color[u]:
                    return False
    return True

def independent(S):
    return not any(A[i, j] for i, j in combinations(S, 2))

# All independent-versus-bipartite secondary cuts of each arc complement.
secondary = []
for I in arcs:
    F = V-I
    opts = []
    for k in range(4):
        for tup in combinations(sorted(F), k):
            J = frozenset(tup)
            if independent(J) and bipartite(F-J):
                opts.append(F-J)
    secondary.append(opts)

general = []
for mask in range(1, 1 << (L-1)):
    H = frozenset(i for i in V if mask >> i & 1)
    if bipartite(H) and bipartite(V-H):
        general.append((H, V-H))

def fallback(w):
    w = list(map(int, w))
    n = sum(w)
    def mass(S):
        return sum(w[i]*w[j] for i, j in edges if i in S and j in S)
    m = mass(V)
    for I, opts in zip(arcs, secondary):
        f = mass(V-I)
        e = m-f
        # The outer cut requires b <= p/d. On the inner cut b is
        # bounded by the positive root of x²-sqrt(h)*x-c.
        p, d = 4*n*n-9*e, 6*n
        for B in opts:
            h = mass(B)
            c = f-h
            z = p*p-c*d*d
            if z >= 0 and z*z >= p*p*d*d*h:
                return "secondary arc"
    for H, F in general:
        h, f = mass(H), mass(F)
        e = m-h-f
        # Upward rational enclosures; a pass is exact. If C is PSD,
        # its positive Frobenius norm is at most its trace <= n/2.
        D = 10**8
        a = isqrt(h*D*D)
        b = isqrt(f*D*D)
        a += a*a != h*D*D
        b += b*b != f*D*D
        if (2*n*D-3*a)*(2*n*D-3*b) >= 9*e*D*D:
            return "general bipartite cut"
    return "unresolved"

def search(batches):
    counts = Counter()
    closest = None
    samples = {}
    for w in batches:
        n = w.sum(axis=1)
        n2 = n*n
        deg = w @ A
        wd = w*deg
        m = wd.sum(axis=1)//2
        best = np.full(len(w), -(1 << 62), dtype=np.int64)
        for k in (2, 3, 1):
            # For an independent arc, summing its weighted degrees
            # counts each crossing edge once. Its complement consists
            # of ceil((11-k)/3) consecutive independent color classes.
            chi = (L-k+2)//3
            e = wd.copy()
            for j in range(1, k):
                e += np.roll(wd, -j, axis=1)
            p = 4*n2[:, None]-9*e
            # p >= 0, and p² >= 36 n² b² is the exact outer test.
            # Ando–Lin gives b² <= 2(chi-1)(m-e)/chi.
            z = p*p - (72*(chi-1)//chi)*n2[:, None]*(m[:, None]-e)
            np.maximum(best, z.max(axis=1), out=best)
        counts["simple arc"] += int(np.count_nonzero(best >= 0))
        for idx in np.flatnonzero(best < 0):
            label = fallback(w[idx])
            counts[label] += 1
            samples.setdefault(label, tuple(map(int, w[idx])))
        # Float only selects a representative to print, never decides a pass.
        j = int(np.argmin(best / (n2.astype(float)**2)))
        score = Fraction(int(best[j]), int(n[j])**4)
        if closest is None or score < closest[0]:
            closest = (score, tuple(map(int, w[j])))
    return dict(counts), closest, samples

def grid():
    # Exactly one representative per rotation: force a minimum at 0,
    # then resolve ties lexicographically.
    values = np.array([1, 2, 5, 17], dtype=np.int64)
    for start in range(0, 4**10, 4096):
        x = np.arange(start, min(start+4096, 4**10), dtype=np.int64)
        digits = (x[:, None] // (4**np.arange(10))) % 4
        for v in range(4):
            keep = np.all(digits >= v, axis=1)
            if not keep.any():
                continue
            d = np.column_stack((np.full(keep.sum(), v), digits[keep]))
            radix = 4**np.arange(10, -1, -1)
            code = d @ radix
            ok = np.ones(len(d), dtype=bool)
            for s in range(1, L):
                ok &= code <= np.roll(d, -s, axis=1) @ radix
            if ok.any():
                yield values[d[ok]]

def targeted():
    rng = np.random.default_rng(763011)
    for k in range(120):
        w = rng.integers(1, 16, (512, L), dtype=np.int64)
        if k % 3 == 0:
            w *= rng.choice([1, 2, 5, 13, 51], size=w.shape)
        else:
            t = triangles[k % len(triangles)]
            for row in w:
                for j in t:
                    row[j] += 600 + int(rng.integers(-80, 81))
                if k % 3 == 2:
                    # Split a dominant color class between two compatible
                    # cells whenever that keeps all interclass edges.
                    j = t[int(rng.integers(3))]
                    choices = [u for u in V-set(t) if not A[j, u]
                               and all(A[u, v] for v in t if v != j)]
                    if choices:
                        u = int(rng.choice(choices))
                        q = int(rng.integers(1, row[j]))
                        row[j] -= q
                        row[u] += q
        yield w

print("triangles, general bipartite cuts:", len(triangles), len(general))
print("rotation grid:", search(grid()), flush=True)
print("targeted positive integer weights:", search(targeted()), flush=True)
```
