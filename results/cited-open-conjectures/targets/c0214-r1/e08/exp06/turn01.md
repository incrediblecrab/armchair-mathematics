```python
from functools import cache
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial, lcm
import numpy as np

@cache
def paths(dx, dy):
    return comb(dx + dy, dx) if dx >= 0 and dy >= 0 else 0

def pinned(lam, mu, s):
    # Row i (zero-based) takes its east step for content c at height label+i.
    # A nonintersection at x=c enforces the column comparison with content c-1
    # in the next row. Rows missing from mu start just after their diagonal step.
    h, r = len(lam), len(mu)
    ys = range(r + 1, s + h)
    odd = (h - r) % 2
    common = [('e', lam[i], s + i) for i in range(2, h)]
    if odd:
        common.append(('d', 0, 0))
    common += [('f', mu[i], i + 1) for i in reversed(range(r))]
    # Pin the last east steps by fixing their heights and omitting the steps.
    # Their mutual column inequality is restored by retaining only u <= v.
    left = common + [('e', lam[0] - 1, u) for u in range(1, s + 1)]
    right = common + [('e', lam[1] - 1, v + 1) for v in range(1, s + 1)]

    def free_vectors(nodes):
        return np.array([
            ([paths(x - 1, y - z) for z in ys] + [0] * odd if kind == 'e'
             else [0] * len(ys) + [int(kind == 'd')] * odd)
            for kind, x, y in nodes
        ], dtype=object)

    F, G = free_vectors(left), free_vectors(right)
    pref = F.cumsum(axis=1)
    # The skew forms sum LGV determinants over increasing free starts.
    M = (2 * pref - F - pref[:, -1:]) @ G.T
    for j, (kind, a, b) in enumerate(common):
        if kind == 'f':
            M[:, j] = [paths(x-a, y-b) if k == 'e' else 0 for k,x,y in left]
            M[j, :] = [-paths(x-a, y-b) if k == 'e' else 0 for k,x,y in right]

    # Fraction-free Pfaffian elimination of the common indices. Each trailing
    # entry computes a separate bordered Pfaffian for one pair of pinned labels.
    p, prev, sign = len(common), 1, 1
    while p:
        if M[0, 1] == 0:
            ij = next(((i,j) for i in range(p) for j in range(i+1,p)
                       if M[i,j]), None)
            if ij is None:
                assert p == 2, "zero common block cannot support a filling"
            else:
                for a,b in zip((0,1), ij):
                    if a != b:
                        M[[a,b], :] = M[[b,a], :]
                        M[:, [a,b]] = M[:, [b,a]]
                        sign = -sign
        pivot = M[0,1]
        T = (pivot * M[2:,2:] + M[2:,0:1] * M[1:2,2:]
             - M[2:,1:2] * M[0:1,2:])
        M = T if prev == 1 else T // prev
        p, prev = p - 2, pivot
    H = np.triu(sign * M)
    assert H.min() >= 0 and H[0,0] >= 1
    return H

def direct_small(lam, mu, s):
    # Independent count: the s-1 sublevel diagrams are nested strict partitions.
    d, w = s - 1, lam[0] + 2
    P = np.zeros((w,) * d, dtype=object)
    P[(-1,) * d] = 1
    rev = (slice(None, None, -1),) * d
    for i, hi in enumerate(lam):
        Q = P[rev]
        for axis in range(d):
            Q = Q.cumsum(axis=axis)
        Q = Q[rev]
        P.fill(0)
        lo = mu[i] if i < len(mu) else 0
        for parts in combinations_with_replacement(range(lo, hi + 1), d):
            P[parts] = Q[tuple(x + 1 if x else 0 for x in parts)]
    return int(P.sum())

def coefficients(Y, m):
    # Return m! times all ordinary coefficients. Use one extra evaluation to
    # test the degree bound before extracting the coefficients.
    delta, c = Y[:], []
    while delta:
        c.append(delta[0])
        delta = [b-a for a,b in zip(delta, delta[1:])]
    assert len(c) == m+2 and c.pop() == 0 and all(x >= 0 for x in c)
    f, fac = [c[m]], factorial(m)
    for k in range(m-1, -1, -1):
        f = [a-k*b for a,b in zip([0]+f, f+[0])]
        f[0] += c[k] * (fac // factorial(k))
    return f

def run(name, lam, mu, N):
    assert lam[0] == lam[1]+1 == lam[2]+2
    base = sum(lam) - sum(mu)
    ev = [[0] for _ in range(N+1)]
    for s in range(1, base+2*N+2):
        H = pinned(lam, mu, s)
        if s <= base+1:
            ev[0].append(int(H.sum()))
        for n in range(1, N+1):
            if s > base + 2*n + 1:
                continue
            args = range(n+s-1, n-1, -1)
            w = np.array([comb(a,n) for a in args], dtype=object)
            lo = np.array([comb(a,n-1) for a in args], dtype=object)
            hi = np.array([comb(a,n+1) for a in args], dtype=object)
            ev[n].append(int((w @ H) @ w - (lo @ H) @ hi))

    vals, positive, zero, negative = [], 0, 0, 0
    for n,Y in enumerate(ev):
        m = base+2*n
        ext = (lam[0]+n, lam[1]+n) + lam[2:]
        assert Y[1] == 1
        for s in (2,3):
            assert Y[s] == direct_small(ext, mu, s), (name,n,s,Y[s])
        D = lcm(*range(1,m+1))
        L = Fraction(sum((-1)**(s-1)*comb(m,s)*Y[s]*(D//s)
                         for s in range(1,m+1)), D)
        f = coefficients(Y,m)
        assert f[0] == 0 and Fraction(f[1], factorial(m)) == L
        vals.append(L)
        if n:
            positive += sum(x > 0 for x in f[1:])
            zero += sum(x == 0 for x in f[1:])
            if min(f) < 0 and not negative:
                j = next(j for j,x in enumerate(f) if x < 0)
                print("CERTIFICATE", name, "n", n, "lambda", ext, "mu", mu,
                      "degree", j, "coefficient", Fraction(f[j],factorial(m)),
                      "Omega(1)..Omega(m)", Y[1:m+1], flush=True)
            negative += sum(x < 0 for x in f[1:])
    minimum = min(vals[1:])
    print(name, "core cells", base, "n=1..", N,
          "positive/zero/negative nonconstant coefficients", (positive,zero,negative),
          "L strictly decreases including n=0", all(a>b for a,b in zip(vals,vals[1:])),
          "minimum", str(minimum), "at", [i for i in range(1,N+1) if vals[i]==minimum],
          flush=True)
    print("sample (n,L,Omega(2),Omega(3))",
          [(n,str(vals[n]),ev[n][2],ev[n][3]) for n in (0,1,N//2,N)], flush=True)
    return vals

run("seam", (16,15,14,8,6,5,3,1), (9,8,7), 32)
for k in (2,3):
    runs = []
    for word in ("011001","100110"):
        mu = tuple(reversed([i for i,b in enumerate(word*k,1) if b == '1']))
        lam = (6*k+3,6*k+2,6*k+1) + mu
        runs.append(run((word,k), lam, mu, 12))
    a,b = runs
    print("k", k, "signs L(011001)-L(100110) at n=0..12",
          [(x>y)-(x<y) for x,y in zip(a,b)], flush=True)
```
