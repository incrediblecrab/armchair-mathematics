```python
from ctypes import CDLL, POINTER, Structure, c_char_p, c_int, c_size_t, c_ulong
from ctypes.util import find_library
from math import comb, factorial
from pathlib import Path
from time import monotonic

start = monotonic()
N = 301
fac = [factorial(t) for t in range(N+1)]
path = Path("chen13-lis-301-bg73xmb4.hex")
if path.is_file():
    P = [[int(v, 16) for v in line.split()] for line in path.read_text().splitlines()]
else:
    U = [[1] + [0]*N for _ in range(N+2)]
    for t in range(1, N+1):
        b = [comb(t-1, i) for i in range(t)]
        w = [v*v for v in b]
        v = [(i, (b[i]-b[i-1])**2) for i in range(1, (t+1)//2)]
        for k in range(1, t):
            lo, mid, hi = U[k-1:k+2]
            mid[t] = (sum(w[i]*lo[i]*hi[t-1-i] for i in range(t))
                      - sum(c*mid[i]*mid[t-i] for i,c in v))
        for k in range(t, N+2):
            U[k][t] = fac[t]
    P = [[1]] + [[0] + [U[k][t]-U[k-1][t] for k in range(1, t+1)]
                 for t in range(1, N+1)]
assert len(P) == N+1
for t in range(1, N+1):
    assert len(P[t]) == t+1 and sum(P[t]) == fac[t] and min(P[t][1:]) > 0
    assert P[t][0] == 0 and P[t][1] == P[t][-1] == 1
    if t >= 2:
        assert P[t][-2] == (t-1)**2 and P[t][2]+1 == comb(2*t,t)//(t+1)

gmp = CDLL(find_library("gmp"))
class Z(Structure):
    _fields_ = [("alloc", c_int), ("size", c_int), ("limbs", POINTER(c_ulong))]
pz = POINTER(Z)

def api(name, result, *args):
    f = getattr(gmp, "__gmpz_" + name)
    f.restype, f.argtypes = result, args
    return f

init = api("init", None, pz)
clear = api("clear", None, pz)
load = api("import", None, pz, c_size_t, c_int, c_size_t, c_int, c_size_t, c_char_p)
mul = api("mul", None, pz, pz, pz)
add = api("add", None, pz, pz, pz)
sub = api("sub", None, pz, pz, pz)
band = api("and", None, pz, pz, pz)
cmpz = api("cmp", c_int, pz, pz)

def new(raw=None):
    z = Z()
    init(z)
    if raw is not None:
        load(z, len(raw), -1, 1, 0, 0, raw)
    return z

def coeff(a, b, d):
    return sum(P[a][i]*P[b][d-i] for i in range(max(1,d-b), min(a,d-1)+1))

def scan(first_s=47, last_s=591):
    old_width, cache = None, {}
    a, b, tmp = new(), new(), new()
    pairs = positive = zero = negative = below_edge = 0
    smallest, witness = None, None
    def packed(t):
        if t not in cache:
            cache[t] = new(b"".join(c.to_bytes(width, "little") for c in P[t]))
        return cache[t]

    for s in range(first_s, last_s+1):
        lo, hi = max(2, s-300), min(s-45, (s-9)//2)
        assert lo <= hi
        # The largest factorial product on this segment is at its left end.
        bound = fac[lo-1]*fac[s-lo+1]
        width = 32*((1 + (bound+1024).bit_length() + 255)//256)
        if width != old_width:
            for z in cache.values():
                clear(z)
            cache.clear()
            old_width = width
        H = 1 << (8*width-1)
        assert H > bound+600
        def rep(digit, count):
            return digit.to_bytes(width, "little")*count

        edge = 2*(s-2*lo+1)
        bias = new(rep(H-edge, s+1))
        bump = new(rep(4, s+1))
        mask = new(bytes(3*width) + rep(H, s-3))
        mul(a, packed(lo-1), packed(s-lo+1))
        for m in range(lo, hi+1):
            n = s-m
            mul(b, packed(m), packed(n))
            # Each lane is H-edge+A_d-B_d, with neither carry nor borrow.
            # Its high bit is set exactly when A_d-B_d >= edge.
            add(tmp, bias, a)
            sub(tmp, tmp, b)
            band(tmp, tmp, mask)
            if cmpz(tmp, mask) == 0:
                positive += s-3
                local_min = edge  # attained at d=s-1 by P[t,t-1]=(t-1)^2
            else:
                ds = [coeff(m-1,n+1,d)-coeff(m,n,d) for d in range(3,s)]
                local_min = min(ds)
                assert ds[-1] == edge and local_min < edge
                below_edge += 1
                positive += sum(x > 0 for x in ds)
                zero += ds.count(0)
                negative += sum(x < 0 for x in ds)
                if local_min < 0 and witness is None:
                    d = 3 + ds.index(local_min)
                    witness = (m,n,d,coeff(m-1,n+1,d),coeff(m,n,d))
            pairs += 1
            smallest = local_min if smallest is None else min(smallest,local_min)
            a, b = b, a
            edge -= 4
            add(bias, bias, bump)
        for z in (bias, bump, mask):
            clear(z)
        if s % 100 == 0:
            print("through s =", s, "pairs =", pairs, "seconds =", round(monotonic()-start,1), flush=True)
        if witness is not None or monotonic()-start > 260:
            break

    for z in (*cache.values(), a, b, tmp):
        clear(z)
    expected = [(m,t-m) for t in range(first_s,s+1)
                for m in range(max(2,t-300), min(t-45,(t-9)//2)+1)]
    assert len(expected) == pairs
    assert sum(m+n-3 for m,n in expected) == positive+zero+negative
    print("s range:", first_s, s, "pairs:", pairs, "positive:", positive,
          "zero:", zero, "negative:", negative, "minimum D:", smallest,
          "pairs with an interior D below D(m,n,s-1):", below_edge,
          "first negative (m,n,d,A,B):", witness, flush=True)

scan()
```
