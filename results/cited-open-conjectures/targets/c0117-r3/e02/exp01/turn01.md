```python
from math import comb, factorial
from time import monotonic
import ctypes as C
import ctypes.util
import sys

start = monotonic()
N = 200
F = [factorial(n) for n in range(N + 2)]

# U[n][k] is the cumulative LIS count. For Gessel's determinants G_k(z),
# G_{k+1}G_{k-1} = G_k(G'_k+zG''_k)-z(G'_k)^2, z=x^2.
# Solve its degree-n equation for U[n+1][k], multiplying by (n!)^2.
U = [[1] * (N + 2)]
for n in range(N + 1):
    row = [F[n + 1]] * (N + 2)
    row[0], row[1] = 0, 1
    c = [comb(n, i) for i in range(n + 1)]
    a = [v*v for v in c]
    b = [c[i]*(c[i]-c[i+1]) for i in range(n)]
    for k in range(2, n + 1):
        row[k] = (sum(a[i]*U[i][k+1]*U[n-i][k-1] for i in range(n+1))
                  - sum(b[i]*U[i+1][k]*U[n-i][k] for i in range(n)))
    U.append(row)

# Lists start at degree 1, so product lists start at degree 2.
P = [[]] + [[U[n][k]-U[n][k-1] for k in range(1, n+1)]
            for n in range(1, N+2)]
B = [[]] + [[(n+1)*U[n][k]-U[n+1][k] for k in range(1, n+1)]
            for n in range(1, N+1)]
for n in range(1, N+1):
    assert U[n][2] == comb(2*n, n)//(n+1)
    assert sum(P[n]) == F[n] and min(P[n]) > 0
    assert all(0 <= b <= (n+1)*p for p, b in zip(P[n], B[n]))
    assert P[n+1] == [(n+1)*p-b+prev for p,b,prev in
                       zip(P[n]+[0], B[n]+[0], [0]+B[n])]
assert P[6] == [1, 131, 381, 181, 25, 1]

# Use GMP, if available, just to accelerate exact integer multiplication.
try:
    from gmpy2 import mpz as prepare
    def mul(a, b): return int(a*b)
    def release(a): pass
    backend = "gmpy2"
except ImportError:
    lib = ctypes.util.find_library("gmp")
    if not lib:
        prepare, mul = int, int.__mul__
        def release(a): pass
        backend = "Python integers"
    else:
        lib = C.CDLL(lib)
        class Z(C.Structure):
            _fields_ = [("alloc", C.c_int), ("size", C.c_int), ("data", C.c_void_p)]
        zp = C.POINTER(Z)
        def bind(name, args, result=None):
            f = getattr(lib, "__gmpz_"+name)
            f.argtypes, f.restype = args, result
            return f
        init = bind("init", [zp])
        release = bind("clear", [zp])
        imp = bind("import", [zp,C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_char_p])
        exp = bind("export", [C.c_void_p,C.POINTER(C.c_size_t),C.c_int,C.c_size_t,
                              C.c_int,C.c_size_t,zp], C.c_void_p)
        times = bind("mul", [zp,zp,zp])
        tmp, count = Z(), C.c_size_t()
        init(tmp)
        maxwidth = ((2*(N+1)*F[N]**2).bit_length()+7)//8
        buf = C.create_string_buffer((2*N+2)*maxwidth)
        mem = memoryview(buf).cast("B")
        def prepare(v):
            z = Z()
            init(z)
            raw = v.to_bytes((v.bit_length()+7)//8, "little")
            imp(z,len(raw),-1,1,0,0,raw)
            return z
        def mul(a,b):
            times(tmp,a,b)
            exp(buf,C.byref(count),-1,1,0,0,tmp)
            return int.from_bytes(mem[:count.value], "little")
        backend = "libgmp"
print("Exact rows through", N+1, "ready;", backend, flush=True)

for parity in (0, 1):  # parity of the paper's total m+n=s+t+1
    pairs = 0
    stats = [[0,0,0] for _ in range(3)]  # negative, zero, positive: W, upper slack, D
    affected = [0,0,0]  # signs of D in union of {j,j+1} for failed bounds at j
    witness = None
    original_witness = None
    for lo in range(1, N+1, 20):
        hi = min(N, lo+19)
        # Each signed coefficient of W, upper slack, or D has magnitude
        # at most (hi+1)*(hi!)^2. A half-radix bias prevents any digit borrow.
        width = ((2*(hi+1)*F[hi]**2).bit_length()+7)//8
        bits = 8*width
        R, H = 1 << bits, 1 << (bits-1)
        def pack(row):
            return prepare(int.from_bytes(b"".join(v.to_bytes(width,"little") for v in row),
                                          "little"))
        pp = [None]+[pack(P[n]) for n in range(1,hi+1)]
        bb = [None]+[pack(B[n]) for n in range(1,hi+1)]
        bias, bias1 = [0], [0]
        for _ in range(2*hi+1):
            bias.append((bias[-1]<<bits)+H)
            bias1.append((bias1[-1]<<bits)+H-1)
        for t in range(max(2,lo),hi+1):
            for s in range(1 if (t&1)==parity else 2,t,2):
                assert (s+t+1)%2 == parity
                L = s+t-1
                w = mul(pp[s],bb[t])-mul(bb[s],pp[t])
                z = (t-s)*mul(pp[s],pp[t])-w
                d = z+(w<<bits)
                negs = []
                for i,(v,l) in enumerate(((w,L),(z,L),(d,L+1))):
                    neg = ~(v+bias[l]) & bias[l]
                    pos = (v+bias1[l]) & bias[l]
                    nn, np = neg.bit_count(), pos.bit_count()
                    stats[i][0] += nn
                    stats[i][1] += l-nn-np
                    stats[i][2] += np
                    negs.append(neg)
                bad = negs[0] | negs[1]
                if bad:
                    near = bad | (bad<<bits)
                    nn, np = (near & negs[2]).bit_count(), (near & pos).bit_count()
                    affected[0] += nn
                    affected[1] += near.bit_count()-nn-np
                    affected[2] += np
                    if witness is None:
                        j = ((bad & -bad).bit_length()-1)//bits
                        def digit(v,l,i): return (((v+bias[l])>>(bits*i)) & (R-1))-H
                        witness = (s,t,j+2,digit(w,L,j),digit(z,L,j),
                                   digit(d,L+1,j),digit(d,L+1,j+1))
                if negs[2] and original_witness is None:
                    j = ((negs[2] & -negs[2]).bit_length()-1)//bits
                    original_witness = (s+1,t,j+2,(((d+bias[L+1])>>(bits*j)) & (R-1))-H)
                    print("Negative original (m,n,degree,value):", original_witness, flush=True)
                pairs += 1
            if monotonic()-start > 265:
                print("Partial parity",parity,"through t =",t,"pairs",pairs,
                      "sign counts",stats,"affected",affected,"bound witness",witness,flush=True)
                sys.exit()
        for v in pp[1:]+bb[1:]:
            release(v)
    print("Completed parity",parity,"pairs",pairs,"sign counts [W,slack,D]",stats,
          "affected D signs",affected,"first (s,t,j,W_j,slack_j,D_j,D_{j+1})",witness,
          "elapsed seconds",round(monotonic()-start,1),flush=True)
```
