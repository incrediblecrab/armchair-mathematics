```python
from collections import Counter
from fractions import Fraction as F
import numpy as np

def quotient_coordinates(n, rows):
    piv = {}
    for j, r in enumerate(rows):
        x, t = r, 1 << j
        while x and x.bit_length() - 1 in piv:
            y, s = piv[x.bit_length() - 1]
            x, t = x ^ y, t ^ s
        assert x, "dependent parent basis"
        piv[x.bit_length() - 1] = (x, t)
    free = [j for j in range(n) if j not in piv]
    def split(x):
        t = 0
        for p in sorted(piv, reverse=True):
            if (x >> p) & 1:
                y, s = piv[p]
                x, t = x ^ y, t ^ s
        return sum(((x >> p) & 1) << j for j, p in enumerate(free)), t
    assert [split(r) for r in rows] == [(0, 1 << j) for j in range(len(rows))]
    g, tags = zip(*(split(1 << j) for j in range(n)))
    return free, np.array(g, dtype=np.intp), tags

def inspect(adj):
    N, k = adj.shape
    dist = np.full(N, -1, dtype=np.int8)
    dist[0] = 0
    front = np.array([0], dtype=np.intp)
    hit = np.empty(N, dtype=bool)
    reps = []
    while front.size:
        reps.append(int(front[0]))
        hit.fill(False)
        hit[adj[front].ravel()] = True
        hit &= dist < 0
        front = np.flatnonzero(hit)
        dist[front] = len(reps)
    assert np.all(dist >= 0)
    D = len(reps) - 1
    dn = dist[adj]
    c = (dn < dist[:, None]).sum(axis=1)
    b = (dn > dist[:, None]).sum(axis=1)
    a = k - c - b
    bad = (c != c[reps][dist]) | (b != b[reps][dist])
    if bad.any():
        i = int(dist[bad].min())
        x, y = reps[i], int(np.flatnonzero(bad & (dist == i))[0])
        triple = lambda z: (int(c[z]), int(a[z]), int(b[z]))
        return D, (i, x, triple(x), y, triple(y)), None
    return D, None, (tuple(map(int, b[reps][:-1])), tuple(map(int, c[reps][1:])))

def scores(g, N, array):
    B, C = array
    k, D = len(g), len(C)
    # Characters of the syndrome group: lambda_t = sum_j (-1)^<t,g_j>.
    parity = np.fromiter((t.bit_count() & 1 for t in range(N)), dtype=np.int8)
    weights = parity[np.arange(N)[:, None] & g].sum(axis=1)
    assert weights[0] == 0 and weights[1:].min() > 0
    assert len(np.unique(weights)) == D + 1
    theta = k - 2 * int(weights[1:].min())
    u = [F(1), F(theta, k)]
    for i in range(1, D):
        c, b = C[i-1], B[i]
        u.append(((theta - (k-b-c))*u[i] - c*u[i-1]) / b)
    assert theta*u[D] == C[-1]*u[D-1] + (k-C[-1])*u[D]
    T = {i: i*i*(1-u[1])/(1-u[i]) for i in range(D//2+1, D+1)}
    margins = {i: (str(t-T[D-1]), str(t-T[D])) for i, t in T.items() if i < D-1}
    return theta, tuple(map(str, u)), {i: str(t) for i,t in T.items()}, margins

def run(name, n, rows):
    free, g, tags = quotient_coordinates(n, rows)
    M = 1 << len(free)
    assert len(set(map(int, g))) == n and 0 not in g
    base = np.arange(2*M, dtype=np.intp)[:, None] ^ g
    D, fail, arr = inspect(base[:M])
    assert fail is None
    print(name, "parent check: D, array, theta1 =", D, arr, scores(g, M, arr)[0], flush=True)

    def representative(z, f):
        x = sum(((z >> j) & 1) << p for j,p in enumerate(free))
        if z & M:
            x ^= rows[(f & -f).bit_length()-1]
        return hex(x)

    failures, witnesses, survivors = Counter(), {}, {}
    for f in range(1, 1 << len(rows)):
        switch = np.array([M*((f & t).bit_count() & 1) for t in tags], dtype=np.intp)
        D, fail, arr = inspect(base ^ switch)
        if fail is not None:
            i, x, tx, y, ty = fail
            key = D, i
            failures[key] += 1
            if key not in witnesses:
                witnesses[key] = (hex(f), representative(x, f), tx, representative(y, f), ty)
        else:
            if arr not in survivors:
                survivors[arr] = [[], scores(g ^ switch, 2*M, arr)]
            survivors[arr][0].append(f)
    passed = sum(len(fs) for fs, _ in survivors.values())
    assert sum(failures.values()) + passed == (1 << len(rows)) - 1
    print("failed by (diameter, first nonuniform layer):", sorted(failures.items()))
    print("witness per class (f, word x, (c,a,b)_x, word y, (c,a,b)_y):", sorted(witnesses.items()))
    print("distance-regular survivors:", passed)
    for arr, (fs, result) in survivors.items():
        print("array, count, first f:", arr, len(fs), hex(fs[0]))
        print("theta1, cosines, scores, interior score margins vs (d-1,d):", result)
    print(flush=True)

G = [0x149f << j for j in range(11)]
run("G23", 23, G)
run("P22", 22, [r & ((1 << 22)-1) for r in G])
run("R22", 22, G[:10] + [0x63a])
```
