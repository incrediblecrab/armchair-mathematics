```python
from collections import Counter
from functools import cache
from itertools import zip_longest
from math import comb

W = 25

@cache
def parts(n, bound):
    if n == 0:
        return ((),)
    return tuple((a,) + p for a in range(min(n, bound), 0, -1)
                 for p in parts(n-a, a))

@cache
def stat(p):
    return sum(i*a for i, a in enumerate(p))

def dominates(p, q):
    gap = 0
    for a, b in zip_longest(p, q, fillvalue=0):
        gap += a-b
        if gap < 0:
            return False
    return True

def addto(a, b):
    if len(a) < len(b):
        a.extend([0]*(len(b)-len(a)))
    for i, x in enumerate(b):
        a[i] += x

def mul(a, b, cap=None):
    if not a or not b:
        return []
    size = len(a)+len(b)-1
    if cap is not None:
        size = min(size, cap)
    c = [0]*size
    for i, x in enumerate(a[:size]):
        if x:
            for j, y in enumerate(b[:size-i]):
                c[i+j] += x*y
    return c

@cache
def gauss(n, r):
    if r == 0 or r == n:
        return (1,)
    p = list(gauss(n-1, r))
    addto(p, (0,)*(n-r) + gauss(n-1, r-1))
    return tuple(p)

@cache
def pieri(v, r):
    out = []
    n = sum(v)+r
    for u in parts(n, n):
        diffs = [a-b for a, b in zip_longest(u, v, fillvalue=0)]
        if any(d not in (0, 1) for d in diffs):
            continue
        mult = Counter(u)
        added = Counter(a for a, d in zip(u, diffs) if d)
        w = [1]
        for a, c in added.items():
            w = mul(w, gauss(mult[a], c))
        out.append((u, w))
    return out

# E_{lambda,mu}(t) = [P_mu(t)] e_{lambda'}, by (6.5)-(6.6).
# E(t)=E(0) K(t), so E(t)^(-1) E(t^-1) is precisely (1.6).
@cache
def E(lam):
    if not lam:
        return {(): [1]}
    r = lam.count(lam[0])
    prev = tuple(x for x in ((a-1 if i < r else a)
                             for i, a in enumerate(lam)) if x)
    out = {}
    for v, f in E(prev).items():
        for u, w in pieri(v, r):
            addto(out.setdefault(u, []), mul(f, w))
    assert out[lam] == [1]
    return out

def normalizer(lam):
    # L_lambda/(1-t)^n = prod_{a,j<=m_a} [j]_t / (1-t)^(n-length).
    f = [1] + [0]*(W-1)
    for m in Counter(lam).values():
        for j in range(2, m+1):
            f = mul(f, [1]*j, W)
    for _ in range(sum(lam)-len(lam)):
        for h in range(1, W):
            f[h] += f[h-1]
    return f

for n in (10, 11, 12):
    ps = parts(n, n)
    R = {}
    pairs = neg = zero = nonunit_top = 0
    firstneg = []
    mins = [None]*W
    maxs = [None]*W
    checksum = 0
    col_matches = 0
    col = (1,)*n
    factorial = [1]
    for j in range(1, n+1):
        factorial = mul(factorial, [1]*j, W)

    for lam in reversed(ps):
        row = E(lam)
        targets = [mu for mu in ps if dominates(lam, mu)]
        assert set(row) == set(targets)
        rrow = {}
        # Solve (D^-1 E(t) D) R = D^-1 E(t^-1) D mod t^25,
        # D_{lambda,lambda}=t^n(lambda). Both sides are polynomial.
        for mu in targets:
            f = row[mu]
            gap = stat(mu)-stat(lam)
            assert len(f)-1 <= gap and f[-1] == 1 and len(f) == gap+1
            g = [0]*W
            for i, x in enumerate(f):
                if gap-i < W:
                    g[gap-i] = x
            rrow[mu] = g
        for v, f in row.items():
            gap = stat(v)-stat(lam)
            if v == lam or gap >= W:
                continue
            for mu, s in R[v].items():
                g = rrow[mu]
                for i, x in enumerate(f[:W-gap]):
                    if x:
                        off = gap+i
                        for h in range(W-off):
                            g[off+h] -= x*s[h]
        R[lam] = rrow
        norm = normalizer(lam)
        for mu, r in rrow.items():
            if lam == (n,):
                # Independent check of parameter order and reversal: (5.1).
                control = [1]+[0]*(W-1)
                for j in range(2, len(mu)+1):
                    for h in range(W-1, j-1, -1):
                        control[h] -= control[h-j]
                assert r == control
            g = mul(norm, r, W)
            pairs += 1
            nonunit_top += (g[0] != 1)
            checksum += sum(g)
            if mu == col:
                col_matches += (g == factorial)
            for h, x in enumerate(g):
                mins[h] = x if mins[h] is None else min(mins[h], x)
                maxs[h] = x if maxs[h] is None else max(maxs[h], x)
                zero += (x == 0)
                if x < 0:
                    neg += 1
                    if len(firstneg) < 5:
                        k = stat(lam)+25
                        U = k*sum(comb(a, 2) for a in lam)+stat(mu)
                        firstneg.append((lam, mu, k, U-h, h, x))
            if lam == (5,4,3) and mu == (3,3,2,2,2):
                print("sample", lam, mu, "h=0..24", g)
    print("n", n, "pairs", pairs, "coefficients", pairs*W,
          "negative", neg, "zero", zero, "nonunit_top", nonunit_top,
          "sum", checksum, "column_factorial_matches", (col_matches, len(ps)),
          "range_h1", (mins[1], maxs[1]), "range_h24", (mins[24], maxs[24]),
          "first_negative_(lambda,mu,k,d,h,value)", firstneg, flush=True)
```
