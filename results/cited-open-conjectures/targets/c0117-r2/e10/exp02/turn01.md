```python
from math import comb, factorial
from time import monotonic

start = monotonic()
N, K = 256, 127
L = N + K - 1
fac = [factorial(s) for s in range(L + 1)]
C = [[comb(s, i) for i in range(s + 1)] for s in range(2*N + 1)]
C2 = [[v*v for v in C[s]] for s in range(L + 1)]
H2 = [[(C[s][i] - (C[s][i-1] if i else 0))**2
       for i in range(s//2 + 1)] for s in range(L + 1)]

# Integer Gessel recurrence. On the right, pair indices i and s+1-i.
p = [[0]*(s+1) for s in range(N+1)]
p[0][0] = 1
old, cur = [1] + [0]*L, [1]*(L+1)
for k in range(1, K+1):
    for s in range(k, N+1):
        p[s][k] = cur[s] - old[s]
    if k == K:
        break
    nxt = fac[:k+2]
    for s in range(k+2, len(cur)-1):
        rhs = sum(w*cur[i]*cur[s+1-i] for i, w in enumerate(H2[s]))
        lhs_rest = 0 if k == 1 else sum(
            C2[s][j]*old[j]*nxt[s-j] for j in range(1, s+1))
        nxt.append(rhs - lhs_rest)
    old, cur = cur, nxt

overlaps = 0
for s in range(1, N+1):
    weights = [fac[j]*C2[s][j] for j in range(s//2+1)]
    for k in range(max((s+1)//2, min(s, K)), s+1):
        a = s-k
        val = sum((-1 if (a-j)%2 else 1)*weights[j]*C[2*s-2*j-1][a-j]
                  for j in range(a+1))
        if k <= K:
            assert p[s][k] == val
            overlaps += 1
        else:
            p[s][k] = val
    assert sum(p[s]) == fac[s] and all(x > 0 for x in p[s][1:])
    assert sum(p[s][:3]) == comb(2*s, s)//(s+1)
    assert p[s][1] == p[s][-1] == 1
    assert s == 1 or p[s][-2] == (s-1)**2
print("rows verified:", N+1, "stable overlaps:", overlaps,
      "seconds:", round(monotonic()-start, 2), flush=True)

# Also leave room to subtract an interior lower bound of at most 510.
nb = ((2*(fac[N]**2 + 512)).bit_length()+7)//8
w = 8*nb
Q = 1 << w
packed = [b"".join(v.to_bytes(nb, "little") for v in row) for row in p]

try:
    from gmpy2 import mpz
    z = [mpz(int.from_bytes(b, "little")) for b in packed]
    def product(i, j):
        return int(z[i]*z[j])
    backend = "gmpy2"
except ImportError:
    import ctypes as ct
    from ctypes.util import find_library
    libname = find_library("gmp")
    if libname:
        lib = ct.CDLL(libname)
        class Z(ct.Structure):
            _fields_ = [("alloc", ct.c_int), ("size", ct.c_int), ("data", ct.c_void_p)]
        P, S, I, V = ct.POINTER(Z), ct.c_size_t, ct.c_int, ct.c_void_p
        def bind(name, args, restype=None):
            f = getattr(lib, "__gmpz_"+name)
            f.argtypes, f.restype = args, restype
            return f
        init = bind("init", [P])
        imp = bind("import", [P, S, I, S, I, S, V])
        mul = bind("mul", [P, P, P])
        exp = bind("export", [V, ct.POINTER(S), I, S, I, S, P], V)
        z = [Z() for b in packed]
        for v, b in zip(z, packed):
            init(v)
            imp(v, len(b), -1, 1, 0, 0, b)
        acc, length = Z(), S()
        init(acc)
        buf = ct.create_string_buffer((2*N+1)*nb)
        view = memoryview(buf).cast("B")
        def product(i, j):
            mul(acc, z[i], z[j])
            exp(buf, ct.byref(length), -1, 1, 0, 0, acc)
            return int.from_bytes(view[:length.value], "little")
        backend = "libgmp"
    else:
        z = [int.from_bytes(b, "little") for b in packed]
        def product(i, j):
            return z[i]*z[j]
        backend = "Python int"
print("product backend:", backend, "bits per digit:", w, flush=True)

maxT = 510
guards = (((1 << (w*(maxT+1)))-1)//(Q-1)) << (w-1)
interior = [0]*(maxT+1)
for t in range(4, maxT+1):
    interior[t] = interior[t-1] | (1 << (w*(t-1)))
low = Q + Q**2

def coefficient(i, j, d):
    return sum(p[i][k]*p[j][d-k] for k in range(max(0,d-j), min(i,d)+1))

# Group counts: pairs, strictly positive coefficients, zero coefficients;
# count degrees 0 through m+n inclusive.
stats = [[0,0,0], [0,0,0]]
cache = [{}, {}]
below_bound = 0
for g in range(255):
    prev = cache[g%2]
    cache[g%2] = {}
    for n in range(max(129,g+1), 256):
        m, t = n-g, 2*n-g
        B = prev.pop(n, None)
        if B is None:
            B = product(m,n)
        A = product(m-1,n+1)
        if n < 255 and m > 1:
            cache[g%2][n+1] = A

        # Test D>=target digitwise. Outside the interior target=0.
        # Inside, test the known top-neighbor margin as a lower bound.
        bound = 1 if m == 1 else 2*(g+1)
        targets = interior[t]+low if m == 1 else interior[t]*bound
        bad = guards ^ ((guards + (A-B) - targets) & guards)
        zeros = 2 if m == 1 else 4  # known endpoints, including degrees 0,1 for m>=2
        while bad:
            bit = bad & -bad
            d = (bit.bit_length()-1)//w
            bad ^= bit
            aa, bb = (A >> (w*d)) & (Q-1), (B >> (w*d)) & (Q-1)
            assert aa == coefficient(m-1,n+1,d) and bb == coefficient(m,n,d)
            if aa < bb:
                print("COUNTEREXAMPLE m n gap d:", m,n,g,d,
                      "\nA =", aa, "\nB =", bb, "\nD =", aa-bb, flush=True)
                raise SystemExit
            below_bound += 1
            zeros += int(aa == bb)
        st = stats[int(g != 0)]
        st[0] += 1
        st[1] += t+1-zeros
        st[2] += zeros
    if g in (0,15,63,127,191,254):
        print("through gap", g, "diagonal / off-diagonal:", stats,
              "below interior bound:", below_bound,
              "seconds:", round(monotonic()-start,2), flush=True)
print("COMPLETE: no negative coefficient", flush=True)
```
