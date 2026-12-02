```python
from functools import cache
from math import comb, factorial, prod
from fractions import Fraction

def partitions(n, r, cap=None):
    if not r:
        if not n:
            yield ()
        return
    hi = n if cap is None else min(n, cap)
    for h in range(hi, (n + r - 1) // r - 1, -1):
        for tail in partitions(n - h, r - 1, h):
            yield (h,) + tail

def indices(lam):
    return tuple(i + h for i, h in enumerate(reversed(lam)))

def vand(J):
    return prod(y - x for i, y in enumerate(J) for x in J[:i])

def exactdiv(x, y):
    q, rem = divmod(x, y)
    assert rem == 0
    return q

@cache
def interpolation(n):
    # Row h extracts n! [t^h] from values at 0,...,n.
    poly = [1]
    for j in range(n + 1):
        poly = [0] + poly
        for k in range(len(poly) - 1):
            poly[k] -= j * poly[k + 1]
    columns = []
    for j in range(n + 1):
        q = [0] * (n + 1)
        v = 0
        for k in range(n, -1, -1):
            v = poly[k + 1] + j * v
            q[k] = v
        assert poly[0] == -j * q[0]
        s = (-1)**(n-j) * comb(n, j)
        columns.append([s * x for x in q])
    return tuple(zip(*columns))

def recover(vals):
    n = len(vals) - 1
    return tuple(exactdiv(sum(x*y for x, y in zip(row, vals)), factorial(n))
                 for row in interpolation(n))

def basis(r, d):
    D = comb(r, 2)
    T = 2 * (d - D)
    N = 2 * (r - 1) + T
    shapes = [l for n in range(T + 1) for l in partitions(n, r)]
    keys = list(map(indices, shapes))
    rowshift = sum(i // 2 for i in range(r))
    slots = d - 2*rowshift + 1
    # Bound on the absolute coefficient sum of every rank-r difference minor.
    bound = factorial(r) * (2 * (1 + N*(d+1)))**(2*d)
    w = bound.bit_length() + 2
    B = 1 << w
    mask = (1 << (slots*w)) - 1
    bias = (mask // (B-1)) * (B//2)
    out = [[] for _ in shapes]
    shifts = [w * (d - rowshift - sum(k//2 for k in K)) for K in keys]

    for t in range(d + 1):
        # P_n(1;z,tz) from (8.1), then Q_m = forward_difference^m P_0.
        P = []
        for n in range(N + 1):
            f = [1] + [0]*N
            for h in range(1, n):
                c = h + (n-h)*t
                for u in range(h, 0, -1):
                    f[u] += c*f[u-1]
            P.append(f)
        hat = []
        for m in range(N + 1):
            weights = [(-1)**(m-j)*comb(m, j) for j in range(m+1)]
            q = [sum(weights[j]*P[j][u] for j in range(m+1))
                 for u in range(N+1)]
            assert not any(q[:(m+1)//2])
            start = m//2
            hat.append(sum(v << (w*i) for i, v in
                           enumerate(q[start:start+slots])) & mask)

        # Remove z^floor(i/2) from row i and z^floor(k/2) from column k.
        @cache
        def minor(K):
            if not K:
                return 1
            i = len(K)-1
            total = 0
            for j, k in enumerate(K):
                a = hat[i+k]
                if i & k & 1:
                    a = (a << w) & mask
                term = a * minor(K[:j] + K[j+1:])
                total += -term if (i+j) % 2 else term
            return total & mask

        for v, K, shift in zip(out, keys, shifts):
            v.append((((minor(K) + bias) >> shift) & (B-1)) - B//2)
        minor.cache_clear()

    C = {}
    for l, vals in zip(shapes, out):
        c = recover(vals)
        assert c == c[::-1]
        C[l] = c[:d//2+1]
    # The coefficient of B_l is C[l]/prod(k!): column Newton expansion
    # followed by determinant-one forward differences in the consecutive rows.
    return T, C

def idet(A):
    A = [row[:] for row in A]
    sign, old = 1, 1
    for i in range(len(A)-1):
        k = next((k for k in range(i, len(A)) if A[k][i]), None)
        if k is None:
            return 0
        if k != i:
            A[k], A[i] = A[i], A[k]
            sign = -sign
        pivot = A[i][i]
        for k in range(i+1, len(A)):
            for j in range(i+1, len(A)):
                A[k][j] = (pivot*A[k][j] - A[k][i]*A[i][j]) // old
        old = pivot
    return sign*A[-1][-1]

def direct(l, d):
    # Independent check: original untransformed minor, ordinary integer
    # evaluations, and full-degree Lagrange interpolation in both variables.
    J = indices(l)
    r = len(J)
    S = comb(r, 2) + sum(J)
    if S < d:
        return (0,)*(d//2+1)
    weights = interpolation(S)[d]
    needed = {i+j for i in range(r) for j in J}
    values = []
    for t in range(d+1):
        factors = {n: [h + (n-h)*t for h in range(1, n)] for n in needed}
        acc = 0
        for z, weight in enumerate(weights):
            if weight:
                P = {n: prod(1 + z*c for c in f) for n, f in factors.items()}
                acc += weight * idet([[P[i+j] for j in J] for i in range(r)])
        values.append(exactdiv(acc, factorial(S)))
    c = recover(values)
    assert c == c[::-1]
    return c[:d//2+1]

def experiment(r, d):
    T, C = basis(r, d)
    m = d//2 + 1
    negatives = [sum(c[p] < 0 for c in C.values()) for p in range(m)]
    zeros = [sum(c[p] == 0 for c in C.values()) for p in range(m)]
    print("BASIS", (r,d), "shapes", len(C), "negative by p", negatives,
          "zero by p", zeros, flush=True)
    if not any(negatives):
        return True

    l0 = (T-1, 1) + (0,)*(r-2)
    if C[l0][-1] >= 0:
        l0 = next(l for l, c in C.items() if min(c) < 0)
    p = max(p for p, v in enumerate(C[l0]) if v < 0)
    mult = prod(factorial(k) for k in indices(l0))
    print("SIGNED BASIS EXAMPLE", "mu", l0, "p", p, "integer numerator", C[l0][p],
          "factorial-Schur coefficient", Fraction(C[l0][p], mult), flush=True)

    # Evaluate at EVERY partition through weight T+24. For a fixed starting
    # weight h, the binomial-minor contribution at lambda of weight n>h is
    # sum_j j * contribution(lambda with j decreased by one) / (n-h).
    # This follows by differentiating det[binom(j,k) u^(j-k)] in u.
    L = T + 24
    Smax = r*(r-1) + L
    Nmax = 2*(r-1) + L
    w = (factorial(r)*(1+Nmax)**Smax).bit_length() + 2
    B = 1 << w
    bias = ((B**m - 1)//(B-1))*(B//2)
    packed = {l: sum(v << (w*p) for p, v in enumerate(c)) for l, c in C.items()}
    prev = {}
    pos = zero = count = contains = 0
    l1 = tuple(v + (8 if i == 0 else 3 if i == 1 else 1)
               for i, v in enumerate(l0))
    for n in range(L+1):
        nxt = {}
        for l in partitions(n, r):
            parents = []
            for i, v in enumerate(l):
                if v > (l[i+1] if i+1 < r else 0):
                    parent = l[:i] + (v-1,) + l[i+1:]
                    parents.append((v+r-1-i, prev[parent]))
            parts = [exactdiv(sum(j*a[h] for j, a in parents), n-h)
                     for h in range(min(n-1, T)+1)]
            if n <= T:
                parts.append(packed[l])
            nxt[l] = parts
            val = sum(parts) + bias
            c = tuple(((val >> (w*p)) & (B-1)) - B//2 for p in range(m))
            count += 1
            pos += sum(v > 0 for v in c)
            zero += c.count(0)
            contains += all(x >= y for x, y in zip(l, l0))
            if min(c) < 0 or l == l1:
                assert direct(l, d) == c
            if min(c) < 0:
                q = next(q for q, v in enumerate(c) if v < 0)
                J = indices(l)
                print("CONFIRMED COUNTEREXAMPLE", "I", tuple(range(r)), "J", J,
                      "exponents (x,a,b)", (comb(r,2)+sum(J)-d,d-q,q),
                      "coefficient", c[q], flush=True)
                raise SystemExit
            if l in (l0, l1):
                J = indices(l)
                print("ACTUAL", "lambda", l, "J", J, "p", p, "raw", c[p],
                      "F", Fraction(c[p], vand(J)), flush=True)
        prev = nxt
    print("EVALUATIONS", (r,d), "weight through", L, "partitions", count,
          "containing example", contains, "positive", pos, "zero", zero,
          "negative", count*m-pos-zero, flush=True)
    return False

succeeded = []
for r, d in [(7,25), (6,20), (5,16), (4,13), (3,11)]:
    if experiment(r, d):
        succeeded.append((r,d))
for r, d in succeeded:
    experiment(r, d+1)
```
