```python
from ctypes.util import find_library
from functools import cache, lru_cache
from itertools import combinations
from math import factorial, prod
from time import monotonic

START_S, END_S = 41, 80
start_time = monotonic()
W = 528
B = 1 << W
assert B > 4 * factorial(9) * 81**80
mask = B - 1
ones = [(B**(s + 1) - 1) // mask for s in range(81)]
signs = [x << (W - 1) for x in ones]

# Compute each product in Python integers; prod's default start is 1.
raw = [prod(h + ((n + 1 - h) << W) for h in range(1, n + 1))
       for n in range(81)]
fac = [factorial(n) for n in range(81)]
assert all((x & mask) == fac[n] for n, x in enumerate(raw))

def dot(v, c, terms):
    return sum(v[i] * c[j] for i, j in terms)

try:
    from gmpy2 import mpz as Z
    backend = "gmpy2"
except ImportError:
    try:
        from flint import fmpz as Z
        backend = "flint"
    except ImportError:
        Z, backend = int, "python"
        libname = find_library("gmp")
        if libname:
            import ctypes as ct
            lib = ct.CDLL(libname)
            class MP(ct.Structure):
                _fields_ = [("alloc", ct.c_int), ("size", ct.c_int),
                            ("limbs", ct.c_void_p)]
            P = ct.POINTER(MP)
            def bind(name, args, result=None):
                f = getattr(lib, "__gmpz_" + name)
                f.argtypes, f.restype = args, result
                return f
            init = bind("init", [P])
            clear = bind("clear", [P])
            setstr = bind("set_str", [P, ct.c_char_p, ct.c_int], ct.c_int)
            addmul = bind("addmul", [P, P, P])
            sizeinbase = bind("sizeinbase", [P, ct.c_int], ct.c_size_t)
            getstr = bind("get_str", [ct.c_void_p, ct.c_int, P], ct.c_void_p)
            buf = ct.create_string_buffer((81 * W + 3) // 4 + 4)
            class Z:
                __slots__ = ("m",)
                def __init__(self, value=0):
                    self.m = MP()
                    init(self.m)
                    if value:
                        assert setstr(self.m, format(value, "x").encode(), 16) == 0
                def __int__(self):
                    assert sizeinbase(self.m, 16) + 2 <= len(buf)
                    getstr(buf, 16, self.m)
                    return int(buf.value, 16)
                def __del__(self):
                    clear(self.m)
            def dot(v, c, terms):
                z = Z()
                for i, j in terms:
                    addmul(z.m, v[i].m, c[j].m)
                return z
            backend = "libgmp"

pos, neg = tuple(map(Z, raw)), tuple(Z(-x) for x in raw)
unit = (Z(1),)
assert int(dot((Z(-7), Z(4)), (Z(13), Z(5)), ((0, 0), (1, 1)))) == -71

def columns(r, e, j=0, lo=0, K=()):
    if j == r - 1:
        assert e >= lo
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
                (lookup[rows[:t] + rows[t + 1:]], i + r * ((q - 1 + t) % 2))
                for t, i in enumerate(rows)))
    C = [pos[c:c+r] + neg[c:c+r] for c in range(82 - r)]

    @lru_cache(maxsize=1200)
    def lower(K):
        if not K:
            return unit
        v, c = lower(K[:-1]), C[K[-1]]
        return tuple(dot(v, c, terms) for terms in plans[len(K)])

    # Retain the earliest (hence most reusable) final-column cofactor vectors.
    saved = {}
    def det(K):
        key = K[:-1]
        v = saved.get(key)
        if v is None:
            u, c = lower(key[:-1]), C[key[-1]]
            v = tuple(dot(u, c, terms) for terms in plans[r-1])
            if len(saved) < 2200:
                saved[key] = v
        return int(dot(v, C[K[-1]], plans[r][0]))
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
                A[i][j], rem = divmod(A[i][j]*pivot - A[i][p]*A[p][j], old)
                assert rem == 0
        old = pivot
    return A[-1][-1]

def independent_coefficient(K, k):
    @cache
    def moment(n):
        p = [1] + [0] * k
        for h in range(1, n + 1):
            for t in range(min(h, k), 0, -1):
                p[t] = h*p[t] + (n + 1 - h)*p[t-1]
            p[0] *= h
        return p
    dp = {0: [1] + [0] * k}
    for i in range(len(K)):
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
    return dp[(1 << len(K)) - 1][k]

orders = range(5, 10)
ev = {r: evaluator(r) for r in orders}
expected = {}
for r in orders:
    p = [1] + [0] * 80
    for j in range(1, r + 1):
        for e in range(j, 81):
            p[e] += p[e-j]
    expected[r] = p

# Counts: minors, ordinary coefficients, zero coefficients, minors failing
# strict increase through the center.
stats = {r: [0, 0, 0, 0] for r in orders}
smallest = None
sample = (0, 1, 2, 13, 15)
print("base=2^528 backend=", backend, flush=True)
for S in range(START_S, END_S + 1):
    counts = []
    for r in orders:
        e = S - r*(r - 1)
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
                print("COUNTEREXAMPLE S,I,K,a exponent,b exponent,coefficient:",
                      S, tuple(range(r)), K, S-k, k, direct, flush=True)
                raise SystemExit

            d0 = prod(fac[j] for j in K) * prod(v-u for u, v in combinations(K, 2))
            assert (x & mask) == d0 and x >> (W*(S + 1)) == 0
            ds = None
            if count == 0 or (S == 41 and K == sample):
                ds = digits(x, S)
                assert ds == ds[::-1] and sum(ds) == det_at_one(K)
                if S == 41 and K == sample:
                    assert ds[3] == independent_coefficient(K, 3)
                    print("sample I,K,d0,d3,d20:", tuple(range(r)), K,
                          ds[0], ds[3], ds[20], flush=True)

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
            if count % 128 == 0 and monotonic() - start_time > 272:
                print("CHECKPOINT; completed through", S-1,
                      "partial S,r,count", S, r, count,
                      "stats", stats, "smallest", smallest, flush=True)
                raise SystemExit
        assert count == expected[r][e]
        counts.append((r, count))
    print("complete S", S, "counts", counts, flush=True)
print("EXHAUSTIVE THROUGH", END_S, "new stats", stats,
      "smallest (value,S,r,K,k)", smallest, flush=True)
```
