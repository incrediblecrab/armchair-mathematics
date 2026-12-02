```python
from math import comb, factorial, prod
from time import monotonic

def bareiss(A):
    n, prev, sign = len(A), 1, 1
    for k in range(n - 1):
        if not A[k][k]:
            t = next((i for i in range(k + 1, n) if A[i][k]), None)
            if t is None:
                return 0
            A[k], A[t] = A[t], A[k]
            sign = -sign
        top = A[k]
        pivot = top[k]
        for row in A[k + 1:]:
            left = row[k]
            for j in range(k + 1, n):
                row[j] = (pivot * row[j] - left * top[j]) // prev
        prev = pivot
    return int(sign * A[-1][-1])

try:
    from gmpy2 import mpz as Big
    backend = "gmpy2"
except ImportError:
    try:
        from flint import fmpz as Big
        backend = "python-flint"
    except ImportError:
        Big, backend = int, "Python int"

def packed_det(A):
    return bareiss([list(map(Big, row)) for row in A])

if Big is int:
    import ctypes as ct
    from ctypes.util import find_library
    libname = find_library("gmp")
    if libname:
        lib = ct.CDLL(libname)
        class Z(ct.Structure):
            _fields_ = [("alloc", ct.c_int), ("size", ct.c_int), ("limbs", ct.c_void_p)]
        ptr = ct.POINTER(Z)
        def bind(name, result, *args):
            f = getattr(lib, "__gmpz_" + name)
            f.restype, f.argtypes = result, args
            return f
        init = bind("init", None, ptr)
        clear = bind("clear", None, ptr)
        setstr = bind("set_str", ct.c_int, ptr, ct.c_char_p, ct.c_int)
        getstr = bind("get_str", ct.c_void_p, ct.c_void_p, ct.c_int, ptr)
        sizeinbase = bind("sizeinbase", ct.c_size_t, ptr, ct.c_int)
        mul = bind("mul", None, ptr, ptr, ptr)
        submul = bind("submul", None, ptr, ptr, ptr)
        divexact = bind("divexact", None, ptr, ptr, ptr)
        swap = bind("swap", None, ptr, ptr)
        backend = "libgmp"
        def packed_det(A):
            n, sign = len(A), 1
            cells = [Z() for _ in range(n*n + 1)]
            for z in cells:
                init(z)
            try:
                T = [cells[n*i:n*i+n] for i in range(n)]
                for row, vals in zip(T, A):
                    for z, v in zip(row, vals):
                        assert setstr(z, format(v, "x").encode(), 16) == 0
                tmp = cells[-1]
                for k in range(n - 1):
                    if not T[k][k].size:
                        t = next((i for i in range(k+1, n) if T[i][k].size), None)
                        if t is None:
                            return 0
                        T[k], T[t] = T[t], T[k]
                        sign = -sign
                    top = T[k]
                    for row in T[k+1:]:
                        for j in range(k+1, n):
                            mul(tmp, top[k], row[j])
                            submul(tmp, row[k], top[j])
                            if k:
                                divexact(tmp, tmp, T[k-1][k-1])
                            swap(tmp, row[j])
                z = T[-1][-1]
                out = ct.create_string_buffer(sizeinbase(z, 16) + 2)
                getstr(out, 16, z)
                return sign * int(out.value, 16)
            finally:
                for z in cells:
                    clear(z)

def interpolate(vals):
    # Newton coefficients at nodes 1,2,..., followed by ordinary-basis conversion.
    newton = []
    for k in range(len(vals)):
        q, rem = divmod(vals[0], factorial(k))
        assert rem == 0
        newton.append(q)
        vals = [v-u for u, v in zip(vals, vals[1:])]
    co = [newton[-1]]
    for k in range(len(newton)-2, -1, -1):
        t = k+1
        co = ([newton[k]-t*co[0]]
              + [co[j-1]-t*co[j] for j in range(1, len(co))]
              + [co[-1]])
    return co

start = monotonic()
totals = [0]*4
print("backend:", backend, flush=True)
print("r e s | S | observed x range | positive zero negative | positive with p,q>=5 | support mismatches | seconds", flush=True)

for r in range(9, 13):
    for e in (2, 3):
        for s in (0, 1):
            t0 = monotonic()
            I, K = tuple(range(r)), tuple(s+e*j for j in range(r))
            R, S, M = comb(r, 2), sum(I)+sum(K), I[-1]+K[-1]
            D = S-R
            bound = factorial(r)*(1+M)**S
            w = (2*bound).bit_length()
            B = 1 << w
            vals = []
            for x in range(1, D+2):
                if monotonic()-start > 267:
                    print("STOP before node", x, "of", D+1, "for", (r,e,s), flush=True)
                    raise SystemExit
                P = [1]
                for n in range(1, M+1):
                    v = x
                    for h in range(1, n):
                        v = ((h*v) << w) + (x+n-h)*v
                    P.append(v)
                vals.append(packed_det([[P[i+j] for j in K] for i in I]))
            co = interpolate(vals)
            pos = zero = neg = interior = mismatches = check = 0
            support, firstneg, sample = [], None, None
            expected_low = r-int(s == 0)
            for u in range(S+1):
                z = co[u] if u <= D else 0
                row = []
                for p in range(S-u+1):
                    c = z & (B-1)
                    z >>= w
                    if c >= B//2:
                        c -= B
                        z += 1
                    assert abs(c) <= bound
                    q = S-u-p
                    pos += c > 0
                    zero += c == 0
                    neg += c < 0
                    interior += c > 0 and min(p,q) >= 5
                    mismatches += (c > 0) != (expected_low <= u <= D)
                    if c < 0 and firstneg is None:
                        firstneg = (u,p,q,c)
                    if u == (expected_low+D)//2 and p == (S-u)//2:
                        sample = (u,p,q,c)
                    row.append(c)
                assert z == 0 and row == row[::-1]
                if any(row):
                    support.append(u)
                v = 0
                for c in reversed(row):
                    v = 3*v+c
                check += v << u
            # Check all decoded coefficients together at (x,a,b)=(2,3,1).
            P = [1]+[2*prod(2+3*h+(n-h) for h in range(1,n)) for n in range(1,M+1)]
            assert check == bareiss([[P[i+j] for j in K] for i in I])
            assert pos+zero+neg == comb(S+2,2)
            totals = [a+b for a,b in zip(totals, (pos,zero,neg,interior))]
            print(r,e,s,"|",S,"|",(min(support), max(support)),"|",pos,zero,neg,
                  "|",interior,"|",mismatches,"|",round(monotonic()-t0,2),flush=True)
            if (r,e,s) in ((9,2,0),(12,3,1)):
                print("interior sample (u,p,q,coefficient):",sample,flush=True)
            if firstneg is not None:
                print("NEGATIVE TO VERIFY: I =",I,"K =",K,"(u,p,q,c) =",firstneg,flush=True)
                raise SystemExit
print("TOTAL positive, zero, negative, positive with p,q>=5:", *totals, flush=True)
```
