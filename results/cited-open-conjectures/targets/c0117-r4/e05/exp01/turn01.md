```python
from math import comb, factorial, gcd
from ctypes import (
    Structure, POINTER, CDLL, c_int, c_size_t, c_void_p, c_char_p,
    byref, create_string_buffer, addressof, string_at,
)
from ctypes.util import find_library

N = 256
fac = [factorial(s) for s in range(N + 1)]
u = [fac.copy() for _ in range(N + 1)]
u[0] = [1] + [0] * N

# For Gessel's determinants U_k(z), z=ab in the two-variable
# Toeplitz determinant, Desnanot-Jacobi gives
# U_{k+1} U_{k-1} = U_k (z U_k')' - z (U_k')^2.
# Extract z^r, multiply by (r!)^2, and pair p with r+1-p.
for r in range(1, N):
    c = [comb(r, p) for p in range(r + 1)]
    c2 = [v*v for v in c]
    sub = [(c[p] - c[p-1])**2 for p in range(1, r//2 + 1)]
    for k in range(1, r + 1):
        a, b, h = u[k+1], u[k-1], u[k]
        h[r+1] = (
            sum(w*a[p]*b[r-p] for p, w in enumerate(c2))
            - sum(w*h[p]*h[r+1-p] for p, w in enumerate(sub, 1))
        )

P = [[1]] + [
    [0] + [u[k][s] - u[k-1][s] for k in range(1, s+1)]
    for s in range(1, N+1)
]
for s in range(1, N+1):
    assert min(P[s][1:]) > 0 and P[s][1] == P[s][-1] == 1
    assert sum(P[s]) == fac[s]
    assert sum(P[s][:3]) == comb(2*s, s)//(s+1)
assert P[8] == [0, 1, 1429, 14337, 17557, 6105, 841, 49, 1]

# Kronecker substitution: each coefficient is <= i! j! < 256^(W).
# Thus multiplying packed rows computes every ordered split without carries.
W = ((fac[N]**2).bit_length() + 7)//8
packed = [b"".join(v.to_bytes(W, "little") for v in row) for row in P]
lib = find_library("gmp")
if lib:
    g = CDLL(lib)
    class Z(Structure):
        _fields_ = [("alloc", c_int), ("size", c_int), ("limbs", c_void_p)]
    zp = POINTER(Z)
    def bind(name, args, restype=None):
        fn = getattr(g, "__gmpz_" + name)
        fn.argtypes, fn.restype = args, restype
        return fn
    init = bind("init", [zp])
    clear = bind("clear", [zp])
    imp = bind("import", [zp, c_size_t, c_int, c_size_t, c_int, c_size_t, c_char_p])
    mul = bind("mul", [zp, zp, zp])
    exp = bind("export", [c_void_p, POINTER(c_size_t), c_int, c_size_t, c_int, c_size_t, zp], c_void_p)
    z = [Z() for _ in packed]
    for v, b in zip(z, packed):
        init(byref(v))
        imp(byref(v), len(b), -1, 1, 0, 0, b)
    tmp = Z()
    init(byref(tmp))
    buf = create_string_buffer((2*N+1)*W)
    def product_bytes(i, j, top):
        mul(byref(tmp), byref(z[i]), byref(z[j]))
        exp(buf, None, -1, 1, 0, 0, byref(tmp))
        return string_at(addressof(buf) + 4*W, (top-3)*W)
else:
    z = [int.from_bytes(b, "little") for b in packed]
    def product_bytes(i, j, top):
        b = (z[i]*z[j]).to_bytes((i+j+1)*W, "little")
        return b[4*W:(top+1)*W]

def coeffs(i, j, top):
    b = product_bytes(i, j, top)
    return [int.from_bytes(b[q:q+W], "little") for q in range(0, len(b), W)]

def direct(i, j, t):
    return sum(P[i][k]*P[j][t-k]
               for k in range(max(1, t-j), min(i, t-1)+1))

# Each incumbent is an exact D/B. The rounded-up screening bound can
# discard only ratios strictly larger than the incumbent.
scale = 1 << 40
best = [None, None]
bound = [0, 0]
counts = [[0, 0, 0], [0, 0, 0]]  # negative, zero, positive
pairs = 0
for S in range(510, 68, -1):
    lo, hi, top = max(2, S-255), S//2, S-65
    prev = coeffs(lo-1, S-lo+1, top)
    for m in range(lo, hi+1):
        n = S-m
        cur = coeffs(m, n, top)
        pairs += 1
        for t, (A, B) in enumerate(zip(prev, cur), 4):
            h = t & 1
            D = A-B
            assert B > 0
            counts[h][1 + (D > 0) - (D < 0)] += 1
            if D < 0:
                assert (A, B) == (direct(m-1, n+1, t), direct(m, n, t))
                print("UPWARD STEP", (m, n, t), "A", A, "B", B, flush=True)
            elif D and (best[h] is None or D*scale <= bound[h]*B):
                old = best[h]
                if old is None or D*old[1] < old[0]*B:
                    best[h] = (D, B, m, n, t)
                    bound[h] = (D*scale+B-1)//B
        prev = cur

if lib:
    for v in z:
        clear(byref(v))
    clear(byref(tmp))

tops = [m+n-65 for n in range(2, 256) for m in range(2, n+1)
        if m+n >= 69]
assert len(tops) == pairs
assert sum(counts[0]) == sum(t//2-1 for t in tops)
assert sum(counts[1]) == sum((t-3)//2 for t in tops)
print("rows through", N, "nonempty pairs", pairs, "triples", sum(map(sum, counts)))
for h, label in enumerate(("even", "odd")):
    print(label, "negative/zero/positive", counts[h])
    if best[h]:
        D, B, m, n, t = best[h]
        assert B == direct(m, n, t) and B+D == direct(m-1, n+1, t)
        g0 = gcd(D, B)
        print("minimum", label, "(m,n,t)", (m,n,t), "deficit", m+n-t,
              "floor(10^18 D/B)", 10**18*D//B)
        print("exact reduced D/B", f"{D//g0}/{B//g0}")
```
