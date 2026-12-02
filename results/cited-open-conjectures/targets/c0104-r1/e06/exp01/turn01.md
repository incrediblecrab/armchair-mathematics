```python
import ctypes as C
import ctypes.util
import itertools
import math
import sys
import time
from functools import lru_cache

import numpy as np

start = time.monotonic()
deadline = start + 265

# Each slot is a base-B digit; evaluating at (x,a,b)=(B^stride,B,1)
# therefore computes the determinant and all its coefficients at once.
lib = ctypes.util.find_library("gmp")
if lib:
    gmp = C.CDLL(lib)

    class Z(C.Structure):
        _fields_ = [("alloc", C.c_int), ("size", C.c_int), ("data", C.c_void_p)]

    ptr = C.POINTER(Z)

    def bind(name, result, *args):
        f = getattr(gmp, "__gmpz_" + name)
        f.restype, f.argtypes = result, list(args)
        return f

    init = bind("init", None, ptr)
    clear = bind("clear", None, ptr)
    imp = bind("import", None, ptr, C.c_size_t, C.c_int, C.c_size_t,
               C.c_int, C.c_size_t, C.c_void_p)
    exp = bind("export", C.c_void_p, C.c_void_p, C.POINTER(C.c_size_t),
               C.c_int, C.c_size_t, C.c_int, C.c_size_t, ptr)
    addmul = bind("addmul", None, ptr, ptr, ptr)
    submul = bind("submul", None, ptr, ptr, ptr)
    bits = bind("sizeinbase", C.c_size_t, ptr, C.c_int)

    class Num:
        __slots__ = ("p",)

        def __init__(self, value=0):
            self.p = C.pointer(Z())
            init(self.p)
            if value:
                raw = value.to_bytes((value.bit_length() + 7) // 8, "little")
                imp(self.p, len(raw), -1, 1, 0, 0, raw)

        def __del__(self):
            clear(self.p)

    def dot(terms, old, col):
        v = Num()
        for idx, row, plus in terms:
            (addmul if plus else submul)(v.p, old[idx].p, col[row].p)
        return v

    def raw_digits(v, w):
        n = (bits(v.p, 2) + 8*w - 1) // (8*w)
        buf = C.create_string_buffer(n*w)
        exp(buf, None, -1, 1, 0, 0, v.p)
        raw = buf.raw
        if v.p.contents.size < 0:
            raw = (-int.from_bytes(raw, "little")).to_bytes((n+1)*w, "little", signed=True)
        return raw
else:
    Num = int

    def dot(terms, old, col):
        return sum(old[idx] * col[row] * (1 if plus else -1)
                   for idx, row, plus in terms)

    def raw_digits(v, w):
        n = (abs(v).bit_length() + 8*w - 1) // (8*w) + (v <= 0)
        return v.to_bytes(n*w, "little", signed=(v < 0))

def parts(n, r, cap):
    if r == 0:
        if n == 0:
            yield ()
        return
    for v in range(min(n, cap), (n+r-1)//r - 1, -1):
        for tail in parts(n-v, r-1, v):
            yield (v,) + tail

def scan(r):
    R = r*(r-1)//2
    top = 2*R + 24
    stride = top + 1
    groups = [[tuple(i+v for i, v in enumerate(reversed(nu)))
               for nu in parts(d, r, d)] for d in range(25)]
    N = 2*r-2+24
    mass = [1] + [(n+1)**(n-1) for n in range(1, N+1)]
    assert all(mass[n]**2 <= mass[n-1]*mass[n+1] for n in range(1, N))
    # Log convexity makes the sorted matching maximize the Leibniz term
    # at (1,1,1). Its mass bounds every coefficient of that term.
    bound = math.factorial(r)*max(math.prod(mass[i+j] for i,j in enumerate(K))
                                  for group in groups for K in group)
    w = ((2*bound).bit_length()+7)//8
    sh = 8*w
    sx = sh*stride

    # For every positive column j divide that whole column by x.
    P = [1]
    Q = [None]
    for n in range(1, N+1):
        z = 1
        for h in range(1,n):
            z = (z << sx) + h*(z << sh) + (n-h)*z
        Q.append(Num(z))
        P.append(z << sx if n < r else None)
    cols = [tuple(Num(P[i]) for i in range(r))]
    cols += [tuple(Q[i+j] for i in range(r)) for j in range(1,r+24)]

    rows = [list(itertools.combinations(range(r), k)) for k in range(r+1)]
    trans = [None]
    for k in range(1,r+1):
        ids = {u:i for i,u in enumerate(rows[k-1])}
        trans.append([[(ids[u[:h]+u[h+1:]], u[h], (k-1-h)%2 == 0)
                       for h in range(k)] for u in rows[k]])

    caches = [lambda prefix: (Num(1),)]
    for k in range(1,r):
        def build(prefix, k=k):
            prev = caches[k-1](prefix[:-1])
            col = cols[prefix[-1]]
            return tuple(dot(terms, prev, col) for terms in trans[k])

        avg_bytes = max(512, len(rows[k])*w*stride*(k*k+24*k//r+1))
        cap = max(10, min(1600, 24_000_000//avg_bytes))
        caches.append(lru_cache(maxsize=cap)(build))

    count = positive = total = interior_zeros = 0
    sample = None
    try:
        for d, group in enumerate(groups):
            for K in group:
                if time.monotonic() > deadline:
                    print("PAUSE", "rank", r, "last complete size", d-1,
                          "representatives including partial size", count, flush=True)
                    return False
                S = 2*R+d
                offset = r-(K[0] == 0)
                det = dot(trans[r][0], caches[-1](K[:-1]), cols[K[-1]])
                raw = raw_digits(det, w)
                digits = np.frombuffer(raw, np.uint8).reshape(-1,w)
                neg = np.flatnonzero(digits[:,-1] >= 128)
                if neg.size:
                    k = int(neg[0])
                    ux, pa = divmod(k, stride)
                    coeff = int.from_bytes(raw[k*w:(k+1)*w], "little") - (1 << sh)
                    print("NEGATIVE: I,K,(x,a,b),coefficient",
                          tuple(range(r)), K, (ux+offset,pa,S-ux-offset-pa), coeff,
                          flush=True)
                    return False

                nz = np.flatnonzero(digits.any(axis=1))
                xx, aa = nz//stride + offset, nz%stride
                assert len(nz) and np.all(xx+aa <= S)
                assert np.all(xx <= S-R)
                positive += len(nz)
                total += math.comb(S+2,2)
                interior_zeros += sum(S-x+1 for x in range(offset,S-R+1))-len(nz)
                count += 1
                if d == 24 and K[-1] == r-1+24:
                    x = r+3
                    a = (S-x)//4
                    k = (x-offset)*stride+a
                    sample = (K, (x,a,S-x-a),
                              int.from_bytes(raw[k*w:(k+1)*w], "little"))
            if d in (12,18,22,24):
                print("rank,size,minors,positive,zero,holes,seconds",
                      r,d,count,positive,total-positive,interior_zeros,
                      round(time.monotonic()-start,1), flush=True)
        print("COMPLETE", r, "S <=", top, "sample K,exponents,coefficient", sample,
              flush=True)
        return True
    finally:
        for f in caches[1:]:
            f.cache_clear()
        caches.clear()

print("arithmetic", lib or "Python int", flush=True)
for rank in range(4,9):
    if not scan(rank):
        break
```
