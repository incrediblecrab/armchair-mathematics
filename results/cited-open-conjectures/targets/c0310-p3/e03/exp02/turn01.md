```python
from itertools import combinations
from math import factorial, prod
import ctypes as C
from ctypes.util import find_library

def bareiss(A):
    A = [row[:] for row in A]
    prev = 1
    for p in range(len(A) - 1):
        pivot = A[p][p]
        assert pivot != 0
        for i in range(p + 1, len(A)):
            for j in range(p + 1, len(A)):
                num = pivot * A[i][j] - A[i][p] * A[p][j]
                A[i][j], rem = divmod(num, prev)
                assert rem == 0
        prev = pivot
    return A[-1][-1]

# Use GMP's exact division for the large packed integers when available.
packed_det = bareiss
libname = find_library("gmp")
if libname:
    lib = C.CDLL(libname)
    class Z(C.Structure):
        _fields_ = [("alloc", C.c_int), ("size", C.c_int), ("limbs", C.c_void_p)]
    P = C.POINTER(Z)
    def bind(name, result, *args):
        f = getattr(lib, "__gmpz_" + name)
        f.restype, f.argtypes = result, args
        return f
    init = bind("init", None, P)
    clear = bind("clear", None, P)
    setstr = bind("set_str", C.c_int, P, C.c_char_p, C.c_int)
    mul = bind("mul", None, P, P, P)
    submul = bind("submul", None, P, P, P)
    divexact = bind("divexact", None, P, P, P)
    sizebase = bind("sizeinbase", C.c_size_t, P, C.c_int)
    getstr = bind("get_str", C.c_void_p, C.c_void_p, C.c_int, P)

    def packed_det(rows):
        r = len(rows)
        A = [[C.pointer(Z()) for _ in row] for row in rows]
        cells = [x for row in A for x in row]
        for x in cells:
            init(x)
        try:
            for i in range(r):
                for j in range(r):
                    assert setstr(A[i][j], format(rows[i][j], "x").encode(), 16) == 0
            for p in range(r - 1):
                pivot = A[p][p]
                assert pivot.contents.size != 0
                for i in range(p + 1, r):
                    for j in range(p + 1, r):
                        x = A[i][j]
                        mul(x, x, pivot)
                        submul(x, A[i][p], A[p][j])
                        if p:
                            divexact(x, x, A[p-1][p-1])
            x = A[-1][-1]
            buf = C.create_string_buffer(sizebase(x, 16) + 2)
            getstr(buf, 16, x)
            return int(buf.value, 16)
        finally:
            for x in cells:
                clear(x)

for m in (4, 5, 6):
    r = 2*m
    I = tuple(range(r))
    blocks = []
    L = 0
    for h in range(m):
        w = (4, 7, 5, 6)[h % 4]
        blocks.append(((L, L+w), (L+1, L+w-1)))
        L += w+1
    S = sum(I) + sum(sum(outer) for outer, inner in blocks)
    N = I[-1] + blocks[-1][0][1]
    bound = factorial(r) * (N+1)**S
    q = (2*bound).bit_length()
    B = 1 << q
    c = [prod(h + (n+1-h)*B for h in range(1, n+1)) for n in range(N+1)]
    c_at_one = [(n+1)**n for n in range(N+1)]
    pos = zero = neg = increasing = 0
    mids = []
    for mask in range(1 << m):
        J = tuple(j for h, block in enumerate(blocks) for j in block[(mask >> h) & 1])
        assert J == tuple(sorted(set(J))) and sum(I) + sum(J) == S
        z = packed_det([[c[i+j] for j in J] for i in I])
        d = []
        for k in range(S+1):
            v = z & (B-1)
            if v >= B//2:
                v -= B
            assert abs(v) <= bound
            d.append(v)
            z = (z-v) >> q
        assert z == 0 and d == d[::-1]
        endpoint = prod(factorial(j) for j in J) * prod(y-x for x,y in combinations(J, 2))
        assert d[0] == endpoint
        assert sum(d) == bareiss([[c_at_one[i+j] for j in J] for i in I])
        if min(d) < 0:
            k = next(k for k, v in enumerate(d) if v < 0)
            print("NEGATIVE", "I", I, "J", J, "S", S, "k", k, "coefficient", d[k], flush=True)
            raise SystemExit
        pos += sum(v > 0 for v in d)
        zero += d.count(0)
        neg += sum(v < 0 for v in d)
        increasing += all(d[k] < d[k+1] for k in range(S//2))
        mids.append(d[S//2])
        if m == 4 and mask == 5:
            print("mixed example", "I", I, "J", J, "k", S//2, "coefficient", d[S//2], flush=True)
    switches = []
    for h in range(m):
        diffs = [mids[s | (1 << h)] - mids[s] for s in range(1 << m) if not s & (1 << h)]
        switches.append((sum(x > 0 for x in diffs), diffs.count(0), sum(x < 0 for x in diffs)))
    print("r", r, "S", S, "max N", N, "log2 B", q, "minors", len(mids),
          "positive/zero/negative", (pos, zero, neg), "strictly increasing to midpoint", increasing,
          "inward switches at midpoint (up,tie,down) by block", switches, flush=True)
```
