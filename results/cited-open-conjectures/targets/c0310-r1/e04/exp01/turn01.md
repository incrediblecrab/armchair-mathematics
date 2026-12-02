```python
from math import factorial, prod
from itertools import combinations, permutations
from fractions import Fraction
from time import monotonic

def bareiss(A, divide):
    sign, prev = 1, 1
    for k in range(len(A)-1):
        if not A[k][k]:
            h = next((h for h in range(k+1, len(A)) if A[h][k]), None)
            if h is None:
                return 0
            A[k], A[h] = A[h], A[k]
            sign = -sign
        row, pivot = A[k], A[k][k]
        for i in range(k+1, len(A)):
            a, m = A[i], A[i][k]
            for j in range(k+1, len(A)):
                z = pivot*a[j] - m*row[j]
                a[j] = divide(z, prev) if k else z
        prev = pivot
    return sign*A[-1][-1]

try:
    from gmpy2 import mpz, divexact
    def packed_det(c, r, J):
        c = list(map(mpz, c))
        return int(bareiss([[c[i+j] for j in J] for i in range(r)], divexact))
except ImportError:
    import ctypes as C
    from ctypes.util import find_library
    libname = find_library("gmp")
    if libname:
        lib = C.CDLL(libname)
        class Z(C.Structure):
            _fields_ = [("alloc", C.c_int), ("size", C.c_int), ("limbs", C.c_void_p)]
        P = C.POINTER(Z)
        def bind(name, result, *args):
            f = getattr(lib, "__gmpz_" + name)
            f.argtypes, f.restype = args, result
            return f
        init, clear = bind("init", None, P), bind("clear", None, P)
        setstr = bind("set_str", C.c_int, P, C.c_char_p, C.c_int)
        getstr = bind("get_str", C.c_void_p, C.c_void_p, C.c_int, P)
        nbits = bind("sizeinbase", C.c_size_t, P, C.c_int)
        mul, submul, divex = (bind(n, None, P, P, P) for n in ("mul", "submul", "divexact"))
        def packed_det(c, r, J):
            enc = [format(x, "x").encode() for x in c]
            cells = [C.pointer(Z()) for _ in range(r*r)]
            for p in cells:
                init(p)
            try:
                A = [cells[i*r:(i+1)*r] for i in range(r)]
                for i in range(r):
                    for j, u in enumerate(J):
                        assert setstr(A[i][j], enc[i+u], 16) == 0
                sign = 1
                for k in range(r-1):
                    if not A[k][k].contents.size:
                        h = next((h for h in range(k+1, r) if A[h][k].contents.size), None)
                        if h is None:
                            return 0
                        A[k], A[h] = A[h], A[k]
                        sign = -sign
                    row, pivot = A[k], A[k][k]
                    for i in range(k+1, r):
                        a, m = A[i], A[i][k]
                        for j in range(k+1, r):
                            v = a[j]
                            mul(v, v, pivot)
                            submul(v, m, row[j])
                            if k:
                                divex(v, v, prev)
                    prev = pivot
                v = A[-1][-1]
                buf = C.create_string_buffer(nbits(v, 16)+3)
                getstr(buf, 16, v)
                return sign*int(buf.value, 16)
            finally:
                for p in cells:
                    clear(p)
    else:
        from flint import fmpz
        def packed_det(c, r, J):
            c = list(map(fmpz, c))
            return int(bareiss([[c[i+j] for j in J] for i in range(r)], lambda x,y: x//y))

def edge_cancellation(holes, new):
    terms = []
    for perm in permutations(new):
        sign = (-1)**sum(v < u for u,v in combinations(perm, 2))
        terms.append(Fraction(sign, prod(u-p for p,u in zip(holes, perm))))
    return abs(sum(terms))/sum(map(abs, terms))

def test(r, holes, new):
    I = tuple(range(r))
    J = tuple(sorted((set(I)-set(holes)) | set(new)))
    S, M = sum(I)+sum(J), r+J[-1]
    bound = factorial(r)*M**S
    w = (2*bound).bit_length()
    T = 1 << w
    c = []
    for n in range(M):
        v = 1
        for h in range(1, n+1):
            v = ((h*v) << w) + (n+1-h)*v
        c.append(v)
    z = packed_det(c, r, J)
    digits = []
    for k in range(S+1):
        d = z & (T-1)
        z >>= w
        if d >= T//2:
            d -= T
            z += 1
        assert abs(d) <= bound
        digits.append(d)
    edge = prod(factorial(j) for j in J)*prod(v-u for u,v in combinations(J, 2))
    assert z == 0 and digits[0] == edge and digits == digits[::-1]
    at_one = bareiss([[(i+j+1)**(i+j) for j in J] for i in I], lambda x,y: x//y)
    assert sum(digits) == at_one
    neg = [k for k,d in enumerate(digits) if d < 0]
    print("r,holes,new,S,w:", r, holes, new, S, w,
          "positive/zero/negative:", sum(d>0 for d in digits), digits.count(0), len(neg),
          "strict rises to midpoint:", sum(digits[k]<digits[k+1] for k in range(S//2)), "/", S//2,
          "edge |Cauchy det|/permanent:", edge_cancellation(holes,new), flush=True)
    if r == 12 and new[0] == 12:
        print("sample k, exact coefficient:", S//2, digits[S//2], flush=True)
    if neg:
        k = neg[0]
        print("VERIFY NEGATIVE: I,J,k,d =", I,J,k,digits[k], flush=True)
    return len(digits), bool(neg)

cases = [(20, (1,3), (20,21))]
cases += [(r, (1,3,6), (N,N+1,N+3)) for r in (12,16,20,24) for N in (r,2*r,3*r)]
start = monotonic()
total = 0
for r,holes,new in cases:
    tic = monotonic()
    count, found = test(r, holes, new)
    total += count
    elapsed = monotonic()-start
    print("completed coefficients:", total, "case seconds:", round(monotonic()-tic, 2), flush=True)
    if found or elapsed + max(20, 2*(monotonic()-tic)) > 280:
        break
```
