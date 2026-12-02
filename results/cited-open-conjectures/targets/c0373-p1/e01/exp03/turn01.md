```python
from math import comb, isqrt

def lis_count(n, k):
    d = n - k
    assert 2 * k >= n - 1
    term = total = comb(2 * n - 1, d)
    for j in range(d):
        h, r = 2 * (n - j) - 1, d - j
        term, rem = divmod(term * (n - j)**2 * r * (h - r),
                           (j + 1) * h * (h - 1))
        assert rem == 0
        total = term - total
    return total

assert [lis_count(10, k) for k in range(5, 11)] == [
    1100902, 296326, 38281, 2521, 81, 1
]

SCALE = 10**9
try:
    from gmpy2 import mpz as Integer
except ImportError:
    try:
        from flint import fmpz as Integer
    except ImportError:
        Integer = None

if Integer is not None:
    def step(a, b, c):
        square, cross = b * b, a * c
        return square - cross, int((SCALE * cross) // square)
    def sign(a):
        return int(a > 0) - int(a < 0)
else:
    import ctypes as ct
    from ctypes.util import find_library
    path = find_library("gmp")
    if path:
        lib = ct.CDLL(path)
        class Raw(ct.Structure):
            _fields_ = [("alloc", ct.c_int), ("size", ct.c_int),
                        ("limbs", ct.c_void_p)]
        P = ct.POINTER(Raw)
        def bind(name, result, *args):
            f = getattr(lib, "__gmpz_" + name)
            f.restype, f.argtypes = result, args
            return f
        init = bind("init", None, P)
        clear = bind("clear", None, P)
        setstr = bind("set_str", ct.c_int, P, ct.c_char_p, ct.c_int)
        mul = bind("mul", None, P, P, P)
        sub = bind("sub", None, P, P, P)
        scale = bind("mul_ui", None, P, P, ct.c_ulong)
        quot = bind("tdiv_q", None, P, P, P)
        get_ui = bind("get_ui", ct.c_ulong, P)
        class Integer:
            __slots__ = ("v",)
            def __init__(self, value=None):
                self.v = Raw()
                init(self.v)
                if value is not None:
                    assert setstr(self.v, format(value, "x").encode(), 16) == 0
            def __del__(self):
                clear(self.v)
        def step(a, b, c):
            square, cross, delta, q = (Integer() for _ in range(4))
            mul(square.v, b.v, b.v)
            mul(cross.v, a.v, c.v)
            sub(delta.v, square.v, cross.v)
            scale(q.v, cross.v, SCALE)
            quot(q.v, q.v, square.v)
            return delta, get_ui(q.v)
        def sign(a):
            return (a.v.size > 0) - (a.v.size < 0)
    else:
        from decimal import Decimal as Integer, getcontext, Inexact, Rounded
        ctx = getcontext()
        ctx.prec = ctx.Emax = 80_000_000
        ctx.traps[Inexact] = ctx.traps[Rounded] = True
        def step(a, b, c):
            square, cross = b * b, a * c
            return square - cross, int((SCALE * cross) // square)
        def sign(a):
            return int(a > 0) - int(a < 0)

def test(n):
    center = 2 * n - isqrt(2 * n * n) - 1
    lo = center - 24
    counts = [lis_count(n, k) for k in range(lo, center + 25)]
    assert min(counts) > 0
    row = list(map(Integer, counts))
    previous = {}
    print("n, center, input range:", n, center, (lo, lo + 48), flush=True)
    print("s, positive entries, min/max floor(10^9 AC/B^2) at depth s-1,"
          " sites not certified decreasing vs previous depth", flush=True)
    for s in range(1, 13):
        new, bins = [], {}
        for k, (a, b, c) in enumerate(zip(row, row[1:], row[2:]), lo + 1):
            delta, q = step(a, b, c)
            if sign(delta) <= 0:
                print("NONPOSITIVE: n,k,s,sign =", n, k, s, sign(delta),
                      "input window =", (k-s, k+s), flush=True)
                return
            new.append(delta)
            bins[k] = q
        unresolved = [k for k in bins if k in previous and bins[k] >= previous[k]]
        print(s, len(new), min(bins.values()), max(bins.values()), unresolved,
              flush=True)
        row, previous, lo = new, bins, lo + 1

for n in (1024, 1536, 2048):
    test(n)
```
