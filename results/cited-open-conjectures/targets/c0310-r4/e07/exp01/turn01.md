```python
from functools import cache
from itertools import combinations
from math import factorial, prod
from time import monotonic

try:
    from gmpy2 import mpz as Z
except ImportError:
    try:
        from flint import fmpz as Z
    except ImportError:
        Z = int

start = monotonic()
W = 528
B = 1 << W
assert B > 4 * factorial(9) * 81**80
mask = B - 1
ones = [(B**(s + 1) - 1) // mask for s in range(81)]
signs = [x << (W - 1) for x in ones]
F = [prod((h + (n + 1 - h) * Z(B) for h in range(1, n + 1)), Z(1))
     for n in range(81)]
fac = [factorial(n) for n in range(81)]

def columns(r, e, j=0, lo=0, K=()):
    if j == r - 1:
        yield K + (j + e,)
    else:
        for x in range(lo, e // (r - j) + 1):
            yield from columns(r, e - x, j + 1, x, K + (j + x,))

def evaluator(r):
    levels = [list(combinations(range(r), q)) for q in range(r + 1)]
    plans = [[] for _ in levels]
    for q in range(1, r + 1):
        lookup = {rows: i for i, rows in enumerate(levels[q - 1])}
        for rows in levels[q]:
            plans[q].append(tuple(
                (lookup[rows[:t] + rows[t + 1:]],
                 i + r * ((q - 1 + t) % 2))
                for t, i in enumerate(rows)))
    C = [tuple(F[c:c+r]) + tuple(-x for x in F[c:c+r])
         for c in range(82 - r)]

    @cache
    def prefix(K):
        if not K:
            return (Z(1),)
        v, c = prefix(K[:-1]), C[K[-1]]
        return tuple(sum(v[i] * c[j] for i, j in terms)
                     for terms in plans[len(K)])

    final = plans[r][0]
    def det(K):
        v, c = prefix(K[:-1]), C[K[-1]]
        return int(sum(v[i] * c[j] for i, j in final))
    return det

def digits(x, s):
    out = []
    for _ in range(s + 1):
        d = x & mask
        if d >= B // 2:
            d -= B
        out.append(d)
        x = (x - d) >> W
    assert x == 0
    return out

def det_at_one(K):
    r = len(K)
    A = [[(i + j + 1)**(i + j) for j in K] for i in range(r)]
    old = 1
    for p in range(r - 1):
        pivot = A[p][p]
        assert pivot != 0
        for i in range(p + 1, r):
            for j in range(p + 1, r):
                v = A[i][j] * pivot - A[i][p] * A[p][j]
                A[i][j], rem = divmod(v, old)
                assert rem == 0
        old = pivot
    return A[-1][-1]

def independent_coefficient(K, k):
    r = len(K)
    @cache
    def moment(n):
        p = [1] + [0] * k
        for h in range(1, n + 1):
            for t in range(min(h, k), 0, -1):
                p[t] = h * p[t] + (n + 1 - h) * p[t-1]
            p[0] *= h
        return p
    dp = {0: [1] + [0] * k}
    for i in range(r):
        nxt = {}
        for used, p in dp.items():
            for j, c in enumerate(K):
                bit = 1 << j
                if used & bit:
                    continue
                q = moment(i + c)
                sg = (-1)**((used >> (j + 1)).bit_count())
                dst = nxt.setdefault(used | bit, [0] * (k + 1))
                for u, a in enumerate(p):
                    if a:
                        for v in range(min(k - u, i + c) + 1):
                            dst[u + v] += sg * a * q[v]
        dp = nxt
    return dp[(1 << r) - 1][k]

orders = range(5, 10)
ev = {r: evaluator(r) for r in orders}
expected = {}
for r in orders:
    p = [1] + [0] * 80
    for j in range(1, r + 1):
        for e in range(j, 81):
            p[e] += p[e-j]
    expected[r] = p

# Per order: minors, ordinary coefficients, zero coefficients,
# minors not strictly increasing through the center.
stats = {r: [0, 0, 0, 0] for r in orders}
smallest = None
sample = (0, 1, 2, 13, 15)
print("base=2^528 backend=", Z.__module__, flush=True)
for S in range(41, 81):
    counts = []
    for r in orders:
        e = S - r * (r - 1)
        if e <= 20:
            continue
        count = 0
        for K in columns(r, e):
            x = ev[r](K)
            if x < 0 or x & signs[S]:
                ds = digits(x, S)
                k = next(k for k, d in enumerate(ds) if d < 0)
                direct = independent_coefficient(K, k)
                assert direct == ds[k]
                print("COUNTEREXAMPLE", "S", S, "I", tuple(range(r)),
                      "K", K, "a exponent", S-k, "b exponent", k,
                      "coefficient", direct, flush=True)
                raise SystemExit

            d0 = prod(fac[j] for j in K) * prod(v-u for u, v in combinations(K, 2))
            assert (x & mask) == d0 and x >> (W * (S + 1)) == 0
            ds = None
            if count == 0 or (S == 41 and K == sample):
                ds = digits(x, S)
                assert ds == ds[::-1] and sum(ds) == det_at_one(K)
                if S == 41 and K == sample:
                    print("sample I", tuple(range(r)), "K", K,
                          "d0,d3,d20", ds[0], ds[3], ds[20], flush=True)

            # The low-half digits here are d_k - d_{k-1} - 1, with d_{-1}=0.
            m = S // 2
            if (x - (x << W) - ones[m]) & signs[m]:
                stats[r][3] += 1
                if ds is None:
                    ds = digits(x, S)
                stats[r][2] += ds.count(0)
                low, where = min((v, k) for k, v in enumerate(ds))
            else:
                low, where = d0, 0
            if smallest is None or low < smallest[0]:
                smallest = (low, S, r, K, where)
            count += 1
            stats[r][0] += 1
            stats[r][1] += S + 1
            if count % 128 == 0 and monotonic() - start > 275:
                print("TIME CHECKPOINT: exhaustive through S =", S-1,
                      "partial S,r,count =", S, r, count,
                      "stats =", stats, "smallest =", smallest, flush=True)
                raise SystemExit
        assert count == expected[r][e]
        counts.append((r, count))
    print("complete S", S, "counts", counts, flush=True)
print("EXHAUSTIVE THROUGH 80; new stats", stats,
      "smallest new coefficient (value,S,r,K,k)", smallest, flush=True)
```
