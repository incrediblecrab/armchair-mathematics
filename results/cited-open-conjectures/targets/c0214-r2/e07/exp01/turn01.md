```python
from collections import defaultdict, Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, lcm
import numpy as np

def inside(p, q):
    return len(p) <= len(q) and all(x <= y for x, y in zip(p, q))

def connected(lam, mu):
    prev = None
    for i, n in enumerate(lam):
        m = mu[i] if i < len(mu) else 0
        if n == m:
            prev = None
        else:
            seg = (i + m, i + n - 1)
            if i and (prev is None or max(prev[0], seg[0]) > min(prev[1], seg[1])):
                return False
            prev = seg
    return True

def strict_chains(lam, mu):
    # Enumerate the actual interval, independently of T and the moment recurrence.
    h = len(lam)
    lo = mu + (0,) * (h - len(mu))
    states = []
    def visit(i, cap, prefix):
        if i == h:
            states.append(prefix)
            return
        for n in range(lo[i], min(cap, lam[i]) + 1):
            visit(i + 1, max(0, n - 1), prefix + (n,))
    visit(0, lam[0], ())
    assert states[0] == lo and states[-1] == lam
    if len(states) <= 256:
        pred = [[j for j in range(i) if inside(states[j], p)]
                for i, p in enumerate(states)]
        def step(f):
            return [sum(f[j] for j in js) for js in pred]
    else:
        ix = {p: i for i, p in enumerate(states)}
        links = [[] for _ in lam]
        for j, p in enumerate(states):
            for i, n in enumerate(p):
                if n > lo[i]:
                    q = p[:i] + (n - 1,) + p[i+1:]
                    if q in ix:
                        links[i].append((ix[q], j))
        def step(f):
            g = f.copy()
            for group in links:
                for u, v in group:
                    g[v] += g[u]
            return [y - x for x, y in zip(f, g)]
    f = [1] + [0] * (len(states) - 1)
    C = []
    for _ in range(sum(lam) - sum(mu)):
        f = step(f)
        C.append(f[-1])
    D = lcm(*range(1, len(C) + 1))
    S = sum((-1)**(k-1) * c * (D // k) for k, c in enumerate(C, 1))
    return C, D, S

@lru_cache(maxsize=8192)
def isolate_lengths(a):
    # Ascending coefficients of P(L), built by clearing successive denominators.
    p = [a[0]]
    for r in range(1, len(a)):
        p = ([p[0] * (r + 1) + a[r] * factorial(r)]
             + [p[j-1] + (r + 1) * p[j] for j in range(1, len(p))]
             + [p[-1]])
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    assert any(p)
    if min(p) >= 0:
        # Descartes isolates the positive real roots as the empty set.
        # A possible root at zero cannot give a negative value.
        return None, "Descartes: no positive roots"
    from sympy import Poly, Rational, symbols, floor
    x = symbols("L")
    poly = Poly.from_list(p[::-1], x, domain="ZZ")
    roots = poly.intervals(inf=0, eps=Rational(1, 4))
    # Test 0 and integers on both sides of every root. Width < 1 ensures
    # every negative component containing an integer is represented.
    tests = {0, 1}
    for (u, v), mult in roots:
        for endpoint in (u, v):
            n = int(floor(endpoint))
            tests.update(range(max(0, n-1), n+3))
    hit = next((n for n in sorted(tests) if poly.eval(n) < 0), None)
    return hit, "isolated: %d nonnegative root intervals" % len(roots)

def run(b):
    n = 1 << b
    parts = [tuple(j for j in range(b, 0, -1) if m & (1 << (j-1)))
             for m in range(n)]
    covers = defaultdict(list)
    for hi, p in enumerate(parts):
        for i, j in enumerate(p):
            if j == 1 or not hi & (1 << (j-2)):
                low = hi ^ (1 << (j-1))
                if j > 1:
                    low ^= 1 << (j-2)
                covers[i, j].append((low, hi))
    # Row-major cell order is a linear extension. Each interval has exactly
    # one chain adding its difference in that order.
    sweeps = [np.array(covers[c], dtype=np.intp).T for c in sorted(covers, reverse=True)]
    U, V, con = [], [], []
    for v in range(n//2, n):
        lam = (b+1,) + parts[v]
        for u, mu in enumerate(parts):
            if inside(mu, lam):
                U.append(u)
                V.append(v)
                con.append(connected(lam, mu))
    U, V = np.array(U), np.array(V)
    con = np.array(con)
    A = np.zeros((n, n), dtype=np.int64)
    A[np.arange(n), [m ^ (1 << (m.bit_length()-1)) if m else 0 for m in range(n)]] = 1
    moments = []
    degree = np.full(len(U), -1, dtype=np.int16)
    limit = b*(b+1)//2 + b
    for r in range(limit+2):
        peak = max(abs(int(A.min())), abs(int(A.max())))
        if peak == 0:
            break
        assert r <= limit
        z = A[U, V]
        degree[z != 0] = r
        for dtype in (np.int8, np.int16, np.int32, np.int64):
            if peak <= np.iinfo(dtype).max:
                z = z.astype(dtype, copy=False)
                break
        moments.append(z)
        # Each partial sweep matrix has entries 0,+1,-1: the difference
        # of its endpoints uniquely determines which cells were added.
        # Thus n^2*peak bounds conjugation intermediates, even before cancellation.
        if A.dtype != object and peak > (2**63-1)//(n*n+1):
            A = A.astype(object)
        y = A.copy()
        for low, hi in sweeps:
            y[low] += y[hi]
        w = y.T.copy()
        del y
        for low, hi in sweeps:
            w[hi] -= w[low]
        A -= w.T
        del w
    del A
    print("b", b, "admissible", len(U), "connected", int(con.sum()),
          "disconnected", int((~con).sum()), "max degree", int(degree.max()),
          "zero Q connected", int(np.count_nonzero(con & (degree < 0))),
          "nonzero Q disconnected", int(np.count_nonzero(~con & (degree >= 0))), flush=True)
    assert not np.any(~con & (degree >= 0))

    if b <= 4:
        checks = 0
        for i, (u, v) in enumerate(zip(U, V)):
            a = tuple(int(z[i]) for z in moments[:int(degree[i])+1])
            for L in (0, 1, 3):
                lam, mu = (b+1+L,) + parts[v], parts[u]
                C, D, S = strict_chains(lam, mu)
                H = sum((Fraction(z, (r+L+1)*comb(r+L, r)) for r, z in enumerate(a)),
                        Fraction(0))
                assert H == Fraction(S, D), (lam, mu, H, S, D)
                checks += 1
                if (lam, mu) == ((7,3,2,1), (2,1)):
                    e = len(a)-1
                    B = [sum(Fraction(a[r]*comb(k,r), comb(e,r)) for r in range(k+1))
                         for k in range(e+1)]
                    print("known core: a =", a, "B =", list(map(str, B)),
                          "C =", C, "H(3) =", H, flush=True)
        print("independent small chain comparisons", checks, flush=True)

    stats, isolations = Counter(), Counter()
    bestH = bestB = leastPositiveB = None
    bestshape = None
    M = lcm(*range(1, int(degree.max()) + 2))
    for e0 in sorted(set(degree[con].tolist()) - {-1}):
        e = int(e0)
        group = np.flatnonzero(con & (degree == e))
        for start in range(0, len(group), 2048):
            ids = group[start:start+2048]
            a = [z[ids].astype(object) for z in moments[:e+1]]
            active = [r for r in range(e+1) if np.any(a[r])]
            h = np.zeros(len(ids), dtype=object)
            neg_a = np.zeros(len(ids), dtype=bool)
            for r in active:
                h += a[r] * (M // (r+1))
                neg_a |= a[r] < 0
            stats["cores with negative moment"] += int(neg_a.sum())
            j = int(np.argmin(h))
            minH = Fraction(int(h[j]), M)
            if bestH is None or minH < bestH:
                bestH = minH
                idx = ids[j]
                bestshape = ((b+1,) + parts[V[idx]], parts[U[idx]])
            bad = np.zeros(len(ids), dtype=bool)
            for k in range(e+1):
                # w = binom(e,k)*B_k; no rational rounding or sign ambiguity.
                w = np.zeros(len(ids), dtype=object)
                for r in active:
                    if r > k:
                        break
                    w += a[r] * comb(e-r, k-r)
                denom = comb(e, k)
                neg, pos = w < 0, w > 0
                bad |= neg
                stats["negative B"] += int(neg.sum())
                stats["positive B"] += int(pos.sum())
                stats["zero B"] += len(ids) - int(neg.sum()) - int(pos.sum())
                v = Fraction(int(w.min()), denom)
                if bestB is None or v < bestB:
                    bestB = v
                if np.any(pos):
                    v = Fraction(int(w[pos].min()), denom)
                    if leastPositiveB is None or v < leastPositiveB:
                        leastPositiveB = v
            stats["cores with negative B"] += int(bad.sum())
            for j in np.flatnonzero(bad):
                vec = tuple(int(row[j]) for row in a)
                L, method = isolate_lengths(vec)
                isolations[method] += 1
                if L is not None:
                    idx = ids[j]
                    lam, mu = (b+1+L,) + parts[V[idx]], parts[U[idx]]
                    C, D, S = strict_chains(lam, mu)
                    H = sum(Fraction(z, (r+L+1)*comb(r+L,r)) for r,z in enumerate(vec))
                    assert Fraction(S,D) == H < 0
                    print("CERTIFIED COUNTEREXAMPLE", "lambda", lam, "mu", mu,
                          "L", L, "C", C, "D", D, "D*H", S, "H", H, flush=True)
                    return True
    print("b", b, dict(stats), "min B", bestB, "min positive B", leastPositiveB,
          "min connected H(0)", bestH, "at", bestshape,
          "negative-B core root checks", dict(isolations), flush=True)
    return False

for boundary in (1, 2, 3, 4, 10):
    if run(boundary):
        break
```
