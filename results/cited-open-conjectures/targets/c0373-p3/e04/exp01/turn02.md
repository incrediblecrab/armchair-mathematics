```python
from math import comb
import ctypes as ct
from ctypes.util import find_library

N, D, bits = 801, 39, 1152
S = 1 << bits

# F[h,d](z) = (d!)^(2^h) (L^h A)_d(N*(1+z)) / N^(2*d*2^h).
# Store integer V with coefficientwise |S*F - V| <= err*(1+z)^deg.
# All convolutions below are exact: GMP multiplies packed nonnegative
# integers with enough space between coefficients that there are no carries.
g = ct.CDLL(find_library("gmp"))

class Z(ct.Structure):
    _fields_ = [("alloc", ct.c_int), ("size", ct.c_int), ("limbs", ct.c_void_p)]

zp, sz, ci, vp = ct.POINTER(Z), ct.c_size_t, ct.c_int, ct.c_void_p
def bind(name, result, *args):
    f = getattr(g, "__gmpz_" + name)
    f.restype, f.argtypes = result, args
    return f

init = bind("init", None, zp)
clear = bind("clear", None, zp)
imp = bind("import", None, zp, sz, ci, sz, ci, sz, vp)
expz = bind("export", vp, vp, ct.POINTER(sz), ci, sz, ci, sz, zp)
mul = bind("mul", None, zp, zp, zp)

def packed_product(a, b):
    deg = len(a) + len(b) - 2
    width = 8 * ((2*bits + deg + 64)//64)
    def load(x, v):
        raw = b"".join(u.to_bytes(width, "little") for u in v)
        imp(ct.byref(x), len(raw)//8, -1, 8, -1, 0, raw)
    x, y = Z(), Z()
    init(ct.byref(x))
    init(ct.byref(y))
    try:
        load(x, a)
        if a is b:
            mul(ct.byref(x), ct.byref(x), ct.byref(x))
        else:
            load(y, b)
            mul(ct.byref(x), ct.byref(x), ct.byref(y))
        buf = bytearray(width*(deg+1))
        dest = (ct.c_ubyte*len(buf)).from_buffer(buf)
        expz(dest, None, -1, 8, -1, 0, ct.byref(x))
        v = memoryview(buf)
        return [int.from_bytes(v[i:i+width], "little") for i in range(0,len(v),width)]
    finally:
        clear(ct.byref(x))
        clear(ct.byref(y))

def audit(v, deg, err, d):
    assert len(v) == deg+1
    B = 1
    worst = None
    for i, u in enumerate(v):
        # Also audit the bound used to choose the packing width.
        assert 0 <= u <= S*B, ("packing bound", d, i)
        lo = u - err*B
        assert lo > 0, ("uncertified coefficient", d, deg, i, lo.bit_length())
        e = lo.bit_length() - B.bit_length()
        if (lo < (B << e)) if e >= 0 else ((lo << -e) < B):
            e -= 1
        item = (e-bits,d,i)
        if worst is None or item < worst:
            worst = item
        B = B*(deg-i)//(i+1)
    return worst

# Lemma 3.7: d! A_d = sum_j binom(d,j) der(d-j) C_j^2.
C = [[1], [N-1,N]]
der = [1,0]
for j in range(2,D+1):
    p = [0]*(j+1)
    for i,u in enumerate(C[-1]):
        p[i] += (N-j)*u
        p[i+1] += N*u
    for i,u in enumerate(C[-2]):
        p[i] -= (j-1)*u
    C.append(p)
    der.append((j-1)*(der[-1]+der[-2]))
squares = []
for p in C:
    q = [0]*(2*len(p)-1)
    for i,u in enumerate(p):
        for j,v in enumerate(p):
            q[i+j] += u*v
    squares.append(q)

a = []
err = 1
stats = []
for d in range(D+1):
    v = [0]*(2*d+1)
    for j in range(d+1):
        w = comb(d,j)*der[d-j]
        for i,u in enumerate(squares[j]):
            v[i] += w*u
    den = N**(2*d)
    v = [(u << bits)//den for u in v]
    stats.append(audit(v,2*d,err,d))
    a.append(v)
print("depth 0: (uniform lower-bound exponent, d, power of z)", min(stats), flush=True)

for h in range(7):
    # At h=6 certify the stronger X-3Y>0, not just X-rY>=0.
    c = 1 if h < 6 else 3
    t = 1 << h
    # If |V/S| <= (1+z)^m and err <= S, each product has error
    # at most 3*(err/S)*(1+z)^M. The final floor costs at most 1/S.
    assert err <= S
    newerr = 3*(1+c)*err+1
    nxt = [[S]]
    stats = []
    count = 0
    for d in range(1,len(a)-1):
        x = packed_product(a[d],a[d])
        y = packed_product(a[d-1],a[d+1])
        p, q = c*d**t, (d+1)**t
        v = [((q*u-p*w) >> bits)//q for u,w in zip(x,y,strict=True)]
        stats.append(audit(v,4*d*t,newerr,d))
        count += len(v)
        if h < 6:
            nxt.append(v)
    print("depth "+str(h+1) if h < 6 else "depth 6 protection X-3Y",
          "max d", len(a)-2, "positive coefficients", count,
          "worst (exponent,d,power)", min(stats), "error units", newerr, flush=True)
    a, err = nxt, newerr
```
