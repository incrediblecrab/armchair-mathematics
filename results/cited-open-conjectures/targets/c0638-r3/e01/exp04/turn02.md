```python
from ctypes import *
from ctypes.util import find_library
from decimal import Decimal, localcontext
from hashlib import sha256
from math import factorial, isqrt

class MPZ(Structure):
    _fields_ = [("alloc", c_int), ("size", c_int), ("limbs", c_void_p)]

gmp = CDLL(find_library("gmp"))
ptr = POINTER(MPZ)

def bind(name, args):
    f = getattr(gmp, "__gmpz_" + name)
    f.argtypes, f.restype = args, None
    return f

init = bind("init", [ptr])
clear = bind("clear", [ptr])
load = bind("import", [ptr, c_size_t, c_int, c_size_t, c_int, c_size_t, c_void_p])
store = bind("export", [c_void_p, POINTER(c_size_t), c_int, c_size_t, c_int, c_size_t, ptr])
mul = bind("mul", [ptr, ptr, ptr])
low = bind("fdiv_r_2exp", [ptr, ptr, c_ulong])

def edge(m):
    n, k = m**6, 2*m**3
    N = n+k
    nf = factorial(n)
    s = max(nf.bit_length(), N) + 1
    while any(s % d == 0 for d in range(2, isqrt(s)+1)):
        s += 1
    M = (1 << s)-1
    # Every prime divisor of M has ord_p(2)=s, hence is >N.
    # M>n!, so each cumulative count lifts uniquely without CRT.
    width = 8*((2*s+(N+1).bit_length()+63)//64)
    x, y = MPZ(), MPZ()
    init(byref(x))
    init(byref(y))

    def put(v, a):
        data = b"".join(u.to_bytes(width, "little") for u in a)
        load(byref(v), len(data)//8, -1, 8, -1, 0, data)

    def red(v):
        v = (v & M) + (v >> s)
        v = (v & M) + (v >> s)
        return v-M if v >= M else v

    def prod(a, b, t):
        t = min(t, len(a)+len(b)-1)
        put(x, a)
        if a is b:
            mul(byref(x), byref(x), byref(x))
        else:
            put(y, b)
            mul(byref(x), byref(x), byref(y))
        low(byref(x), byref(x), 8*width*t)
        out = create_string_buffer(width*t)
        store(out, None, -1, 8, -1, 0, byref(x))
        data = out.raw
        return [red(int.from_bytes(data[i:i+width], "little"))
                for i in range(0, len(data), width)]

    def inverse(f, t):
        assert f[0] == 1
        g = [1]
        while len(g) < t:
            d = len(g)
            e = min(2*d, t)
            h = prod(f[:e], g, e)
            assert h[0] == 1 and not any(h[1:d])
            g += [(-v) % M for v in prod(g[:e-d], h[d:e], e-d)]
        return g

    cur = [0]*(N+1)
    cur[N] = pow(factorial(N), -2, M)
    for d in range(N, 0, -1):
        cur[d-1] = red(cur[d]*d*d)
    cumul = {}
    prev = None
    scale = nf*nf % M
    try:
        for j in range(1, k+1):
            t = len(cur)-1
            # F_{j-1} F_{j+1} = F_j (z F'_j)' - z (F'_j)^2.
            der = [red(d*cur[d]) for d in range(1, t+1)]
            radial = [red(d*v) for d, v in enumerate(der, 1)]
            num = prod(cur[:t], radial, t)
            sq = prod(der, der, t-1)
            for i, v in enumerate(sq, 1):
                num[i] = (num[i]-v) % M
            nxt = num if prev is None else prod(num, inverse(prev, t), t)
            assert nxt[0] == 1 and nxt[j+1]*factorial(j+1) % M == 1
            if j+1 >= k-2:
                cumul[j+1] = scale*nxt[n] % M
            prev, cur = cur, nxt
    finally:
        clear(byref(x))
        clear(byref(y))

    assert 0 < cumul[k-2] < cumul[k-1] < cumul[k] < cumul[k+1] <= nf
    a,b,c = [cumul[j]-cumul[j-1] for j in (k-1,k,k+1)]
    D = b*b-a*c
    print("m,n,k =", m,n,k, "sign(D) =", (D>0)-(D<0))
    print("floor(10^15 D/(a*c)) =", (10**15*D)//(a*c))
    with localcontext() as ctx:
        ctx.prec = 30
        print("m^2 C =", m*m*(Decimal(b*b)/Decimal(a*c)).ln())
    ds = str(D)
    print("D: digits, first 32, last 32, SHA256(decimal) =",
          len(str(abs(D))), ds[:32], ds[-32:], sha256(ds.encode()).hexdigest(), flush=True)
    if D <= 0:
        print("counts =", a,b,c, "exact D =", D)
    return D

assert edge(2) == 5179806541599883453065226623442842912282211957319360203219309199760031292111454398660727742979800564691814646999577683147503403134832308056420675252809916352031365306313610472
edge(3)
```
