```python
from collections import Counter
from itertools import product

# Types: identity, nonidentity center, row-fixing shear, row rotation.
reps = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)]
def kind(a, b, c):
    return 3 if a else 2 if b else 1 if c else 0

def conv(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                out[i + j] += x * y
    return out

def fixed(A, B, m):
    # For row-fixing elements each x-fiber has three singleton columns
    # (type 0) or one 3-cycle (type 1). Compute total-flow histograms.
    def hist(L):
        u = [1] * (L + 1)
        return (conv(conv(u, u), u), [int(i % 3 == 0) for i in range(3*L + 1)])
    p, q = hist(A*m), hist(B*m)
    # Edge i -> i+1 has net flow P_{i+1} - Q_{i+2}.
    # Reversing the Q histogram shifts each net-flow index by 3*B*m.
    h = {(i, j): conv(p[i], q[j][::-1]) for i, j in product(range(2), repeat=2)}
    def balanced(types):
        edges = [h[types[(i+1) % 3], types[(i+2) % 3]] for i in range(3)]
        return sum(x*y*z for x, y, z in zip(*edges, strict=True))
    return (balanced((0, 0, 0)), balanced((1, 1, 1)), balanced((0, 1, 1)),
            ((A*m + 1)*(B*m + 1))**3)

# Independent count in the original array coordinates, not flow coordinates.
def column_dp(A, B, m, g):
    a, b, c = g
    s, caps = A+B, (A, B, A+B)
    target = 3*s*m
    unseen = set(product(range(3), repeat=2))
    dp = {(0, 0): 1}
    while unseen:
        x, y = min(unseen)
        xx, yy = x, y
        length = 0
        while (xx, yy) in unseen:
            unseen.remove((xx, yy))
            length += 1
            xx, yy = (xx+a) % 3, (yy+b*xx+c) % 3
        assert (xx, yy) == (x, y)
        cap = [m*caps[(r-x) % 3] for r in range(3)]
        factor = Counter()
        for u in range(cap[0]+1):
            for v in range(cap[1]+1):
                w = (u, v, s*m-u-v)
                if not 0 <= w[2] <= cap[2]:
                    continue
                if any(w[r] != w[(r-length*a) % 3] for r in range(3)):
                    continue
                delta = tuple(sum(w[(r-j*a) % 3] for j in range(length)) for r in (0, 1))
                factor[delta] += 1
        nxt = Counter()
        for (i, j), n in dp.items():
            for (u, v), z in factor.items():
                if i+u <= target and j+v <= target:
                    nxt[i+u, j+v] += n*z
        dp = nxt
    return dp.get((target, target), 0)

def det_poly(g):
    a, b, c = g
    fr = sum((r+a) % 3 == r for r in range(3))
    fc = sum((x+a) % 3 == x and (b*x+c) % 3 == 0 for x, y in product(range(3), repeat=2))
    tr = 1 + (fr-1)*(fc-1)
    pairs, rem = divmod(17-tr, 3)
    assert rem == 0
    d = [1]
    for _ in range(17-2*pairs):
        d = conv(d, [1, -1])
    for _ in range(pairs):
        d = conv(d, [1, 1, 1])
    return d

D = list(map(det_poly, reps))
def exact_div(x, d):
    n, r = divmod(x, d)
    assert r == 0, (x, d)
    return n

def multiplicities(T):
    e, z, b, a = T
    # Linear characters indexed by (h,j): (0,0); h!=0,j=0; any h,j!=0.
    # Last entry is the multiplicity of EACH degree-three character.
    out = (exact_div(e+2*z+6*b+18*a, 27), exact_div(e+2*z+6*b-9*a, 27),
           exact_div(e+2*z-3*b, 27), exact_div(e-z, 9))
    assert e == sum(x*n for x, n in zip(out, (1, 2, 6, 6)))
    return out

for A, B in [(1, 1), (1, 2)]:
    # Direct enumeration at every height; no quasipolynomial interpolation.
    # In q=t^(1/3), reciprocity gives degree 51-codeg(P) <= 50.
    F = [fixed(A, B, m) for m in range(55)]
    for g in product(range(3), repeat=3):
        assert column_dp(A, B, 1, g) == F[1][kind(*g)]
    for m in (2, 4):
        for i, g in enumerate(reps):
            assert column_dp(A, B, m, g) == F[m][i]
    T = [tuple(sum(d*F[k-3*i][j] for i, d in enumerate(D[j]) if 3*i <= k)
               for j in range(4)) for k in range(len(F))]
    M = list(map(multiplicities, T))
    assert not any(any(row) for row in M[51:])
    top = max(k for k, row in enumerate(M) if any(row))
    print("s,c =", A+B, (A, B, A+B), "degree in q =", top)
    print("F(1), F(4), T(4), multiplicities(4):", F[1], F[4], T[4], M[4])
    print("multiplicities at top-2, top-1, top:", M[top-2:top+1])
    for lo, hi in [(4, 50), (4, top-3)]:
        rows = [M[k] for k in range(lo, hi+1)]
        print("range", (lo, hi), "minimum for each irrep type:", tuple(map(min, zip(*rows))))
        print("irrep-degree counts [negative, zero, positive]:",
              [sum(n for row in rows for v, n in zip(row, (1, 2, 6, 2))
                   if (v > 0) - (v < 0) == sign) for sign in (-1, 0, 1)])
    for k, row in enumerate(M):
        if min(row) < 0:
            heights = list(range(k, -1, -3))
            fresh = {m: tuple(column_dp(A, B, m, g) for g in reps) for m in heights}
            recount = tuple(sum(D[j][i]*fresh[m][j] for i, m in enumerate(heights)
                                if i < len(D[j])) for j in range(4))
            assert recount == T[k]
            print("NEGATIVE: k, direct F, T, multiplicities:", k, fresh, recount, row)
```
