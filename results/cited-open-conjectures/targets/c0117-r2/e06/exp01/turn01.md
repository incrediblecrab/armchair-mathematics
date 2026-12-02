```python
from math import comb, factorial
from time import monotonic
import ctypes as ct
import ctypes.util
import os
import tempfile

start = monotonic()
N, K = 601, 40
L = N + K - 1
fac = [factorial(s) for s in range(L + 1)]
p = [[0] * (K + 1) for _ in range(N + 1)]

# Integer Toda coefficients after scaling [z^s] by (s!)^2.
# Pairing terms i and s+1-i on the RHS gives a squared binomial difference.
rhs, lhs = [], []
b = [1]
for s in range(L):
    rhs.append([(b[i] - (b[i-1] if i else 0))**2 for i in range(s//2 + 1)])
    lhs.append([v*v for v in b[1:]])
    b = [1] + [x+y for x, y in zip(b, b[1:])] + [1]

old, u = [1] + [0]*L, [1]*(L+1)
for s in range(1, N+1):
    p[s][1] = 1
for k in range(1, K):
    top = L-k
    v = fac[:k+2]  # All permutations of length <=k+1 have width <=k+1.
    for s in range(k+2, top+1):
        a = sum(w*u[i]*u[s+1-i] for i, w in enumerate(rhs[s]))
        if k != 1:
            a -= sum(w*old[i]*v[s-i] for i, w in enumerate(lhs[s], 1))
        v.append(a)
    for s in range(1, N+1):
        p[s][k+1] = v[s]-u[s]
        assert 0 <= p[s][k+1] <= v[s] <= fac[s]
    if k == 1:
        assert all(v[s] == comb(2*s, s)//(s+1) for s in range(top+1))
    old, u = u, v

assert all(sum(p[s]) == fac[s] for s in range(1, K+1))
assert all(p[s][s-1] == (s-1)**2 for s in range(2, K+2))
assert p[10][1:11] == [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
print("Exact Toda rows ready:", N, K, "elapsed", round(monotonic()-start, 2), flush=True)

def conv(a, b, d):
    return sum(p[a][i]*p[b][d-i] for i in range(1, d))

for d in (13, 25, 41):
    best = None
    for m in range((d+34)//2, 601):
        A, B = conv(m-1, m+1, d), conv(m, m, d)
        if best is None or A*best[1] < best[0]*B:
            best = A, B, m
    A, B, m = best
    print("Diagonal minimum: d, m, floor(10^6*(A/B-1)) =", d, m, (A-B)*10**6//B)

# A private, non-executable checkpoint in case the time limit splits the scan.
with tempfile.NamedTemporaryFile(mode="w", prefix="lis-toda-", suffix=".hex", delete=False) as f:
    path = f.name
    for row in p:
        f.write(" ".join(format(x, "x") for x in row) + "\n")
print("Rows checkpoint:", path, flush=True)

bits = (2*fac[N]**2).bit_length()
half = 1 << (bits-1)
assert half > fac[N]**2
ones = sum(1 << (bits*d) for d in range(42))
# Guard minus one distinguishes strict positivity: a missing guard bit means D<=0.
# Since |D| < half, no borrow/carry can cross a digit.
G = (half-1)*ones
masks = {h: sum(half << (bits*d) for d in range(13, h+1)) for h in range(13, 42)}
rows = [sum(x << (bits*i) for i, x in enumerate(row)) for row in p]

libname = ctypes.util.find_library("gmp")
if libname:
    lib = ct.CDLL(libname)
    class Z(ct.Structure):
        _fields_ = [("alloc", ct.c_int), ("size", ct.c_int), ("data", ct.c_void_p)]
    Zp = ct.POINTER(Z)
    def bind(name, args, restype=None):
        fn = getattr(lib, "__gmpz_" + name)
        fn.argtypes, fn.restype = args, restype
        return fn
    init = bind("init_set_str", [Zp, ct.c_char_p, ct.c_int], ct.c_int)
    mul, add, sub, band = [bind(n, [Zp]*3) for n in ("mul", "add", "sub", "and")]
    cmpz = bind("cmp", [Zp]*2, ct.c_int)
    def z(i):
        ptr = ct.pointer(Z())
        assert init(ptr, format(i, "x").encode("ascii"), 16) == 0
        return ptr
    R, guard = [z(x) for x in rows], z(G)
    masks = {h: z(x) for h, x in masks.items()}
    prev, cur, tmp = z(0), z(0), z(0)
else:
    R = rows

print("Digit bits:", bits, "backend:", libname or "Python int", flush=True)
zeros = pairs = triples = 0
for lo, hi in ((2, 150), (151, 300), (301, 600)):
    for t in range(max(46, lo+2), 2*hi+1):
        first, last = max(2, t-hi), min(t//2, t-lo)
        if first > last:
            continue
        if monotonic()-start > 260:
            print("PAUSED before tier,total =", (lo, hi), t,
                  "cumulative pairs,triples,zeros =", pairs, triples, zeros,
                  "checkpoint =", path, flush=True)
            raise SystemExit
        h = min(41, t-33)
        mask = masks[h]
        if libname:
            mul(prev, R[first-1], R[t-first+1])
        else:
            prev = R[first-1]*R[t-first+1]
        for m in range(first, last+1):
            n = t-m
            if libname:
                mul(cur, R[m], R[n])
                add(tmp, guard, prev)
                sub(tmp, tmp, cur)
                band(tmp, tmp, mask)
                flagged = cmpz(tmp, mask) != 0
                prev, cur = cur, prev
            else:
                cur = R[m]*R[n]
                flagged = ((G+prev-cur) & mask) != mask
                prev = cur
            if flagged:
                nonpositive = []
                for d in range(13, h+1):
                    A, B = conv(m-1, n+1, d), conv(m, n, d)
                    if A <= B:
                        nonpositive.append(d)
                    if A < B:
                        print("NEGATIVE (m,n,d,A,B) =", (m,n,d,A,B), flush=True)
                        os.unlink(path)
                        raise SystemExit
                    zeros += (A == B)
                assert nonpositive, (m, n, "packed/scalar disagreement")
        pairs += last-first+1
        triples += (last-first+1)*(h-12)
    expected = sum(max(0, min(41, m+n-33)-12)
                   for n in range(2, hi+1) for m in range(2, n+1))
    assert triples == expected
    print("COMPLETE through n =", hi, "cumulative pairs,triples,zeros =",
          pairs, triples, zeros, "elapsed", round(monotonic()-start, 2), flush=True)
os.unlink(path)
```
