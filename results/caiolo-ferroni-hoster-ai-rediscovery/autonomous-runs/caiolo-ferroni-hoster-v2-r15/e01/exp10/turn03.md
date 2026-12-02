```python
from math import comb
from functools import cache
from time import monotonic
import sympy as sp

start = monotonic()
R = 97
W = 2
width = R * (4*R).bit_length() + 2
X = 1 << width
mask = X - 1
# Evaluation at X packs H exactly: Thm. 4.9 bounds H(1) by
# 2^r times the number of maximal chains, at most (2R)^r.
H = {(W, 0, 0): 1}

uw = 2*R + 2
U = 1 << uw
powers = {z: [z**i for i in range(R+1)]
          for z in (2+U, 1+U, 3+3*U, 1+3*U)}

def rows(a, b):
    for j in range(b+1):
        t = b-j
        c = comb(b, j)
        S = c*powers[2+U][a]*powers[3+3*U][t]
        B = c*powers[1+U][a]*powers[1+3*U][t]
        D = c*3**t
        for i in range(a+t+1):
            yield i, j, S & (U-1), B & (U-1), D if i == a+t else 0
            S >>= uw
            B >>= uw
        assert S == B == 0

def gamma(h):
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        g.append(h[i] - sum(v*comb(d-2*j, i-j) for j, v in enumerate(g)))
    return g

def sign_at(g, point):
    p, e = point  # argument p*2^e
    z = g[-1]
    if e >= 0:
        a = p << e
        for c in reversed(g[:-1]):
            z = z*a + c
    else:
        shift = -e
        for c in reversed(g[:-1]):
            z = z*p + (c << shift)
            shift -= e
    return (z > 0) - (z < 0)

def signs_prove(g, cuts):
    k = len(g)-1
    return (cuts is not None and len(cuts) == k-1
            and all(sign_at(g, t) == (-1)**(k-i) for i, t in enumerate(cuts, 1)))

def separators(g, mesh):
    k = len(g)-1
    exps = [a.bit_length()-b.bit_length() for a, b in zip(g, g[1:])]
    runs = []
    for e in range(max(exps)+2, min(exps)-4, -1):
        for p in range((2 << mesh)-1, (1 << mesh)-1, -1):
            t = -p, e-mesh
            s = sign_at(g, t)
            if s:
                if not runs or runs[-1][0] != s:
                    runs.append((s, []))
                runs[-1][1].append(t)
    if len(runs) == k+1:
        cuts = [run[len(run)//2] for _, run in runs[1:-1]]
        assert signs_prove(g, cuts)
        return cuts

def sturm(P):
    Q = P.sqf_part()
    A, B = Q, Q.diff()
    chain = [A]
    while not B.is_zero:
        chain.append(B)
        divisor = B if B.LC() > 0 else -B
        A, B = B, (-A.prem(divisor)).primitive()[1]
    def var(seq):
        s = [1 if v > 0 else -1 for v in seq if v]
        return sum(a != b for a, b in zip(s, s[1:]))
    return Q.degree(), var([f.LC()*(-1)**f.degree() for f in chain]), var([f.TC() for f in chain])

def store(t, a, b, numerator, const):
    z, rem = divmod(numerator, mask)
    assert rem == 0 and z > 0
    H[t, a, b] = z
    h = []
    for _ in range(r):
        h.append(z & mask)
        z >>= width
    assert z == 0 and h[0] == const and h == h[::-1]
    return h

cases = roots = repeats = fallbacks = 0
x = sp.Symbol("x")
for r in range(1, R+1):
    @cache
    def weight(t, i, j):
        d = r-i-2*j-int(t != W)
        assert d >= 0
        if d == 0:
            return 0
        z = H[t, i, j]
        v = (z << (width*(d+1))) - z
        return v if d % 2 else -v

    rhs = ((-1)**r * mask) << (width*r)
    for b in range(r//2+1):
        a = r-2*b
        val = rhs
        for i, j, _, B, _ in rows(a, b):
            val += B*weight(W, i, j)
        store(W, a, b, val, 2**b)

    cuts = None
    for n in range((r-1)//2+1):
        m = r-1-2*n
        one, corr = rhs, 0
        for i, j, S, B, D in rows(m, n):
            t, w = weight(1, i, j), weight(W, i, j)
            one += S*t + B*w
            if D and m+n:
                corr += D*(weight(0, i, j)-t-w)
        store(1, m, n, one, 2**m*3**n)
        if not m+n:
            continue
        h = store(0, m, n, one+corr, 2**m*3**n-2**n)
        if min(m, n) < 2:
            continue
        g = gamma(h)
        while g[-1] == 0:
            g.pop()
        assert min(g) > 0
        if not signs_prove(g, cuts):
            for mesh in (3, 5):
                cuts = separators(g, mesh)
                if cuts is not None:
                    break
        if cuts is not None:
            distinct = 2*(len(g)-1) + int(r-1 > 2*(len(g)-1))
        else:
            fallbacks += 1
            P = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)
            d, vm, vz = sturm(P)
            if vm-vz != d:
                print("COUNTEREXAMPLE:", (m, n), "H ascending:", h,
                      "squarefree degree, V(-inf), V(0):", (d, vm, vz), flush=True)
                raise SystemExit
            distinct = d
        roots += distinct
        repeats += int(distinct < r-1)
        cases += 1
        if r == R and n in (2, (r-1)//4, (r-3)//2):
            print("boundary (m,n), H(0), distinct negative roots:",
                  (m, n), h[0], distinct, flush=True)
    weight.cache_clear()
    if r % 10 == 0 or r == R or monotonic()-start > 235:
        print("all ranks through", r, "cases", cases, "sum distinct negative roots", roots,
              "repeated-root cases", repeats, "Sturm fallbacks", fallbacks, flush=True)
    if monotonic()-start > 235:
        break
```
