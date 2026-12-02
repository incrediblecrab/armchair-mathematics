```python
from math import comb, factorial
from fractions import Fraction
from functools import lru_cache

N = 278  # The left odd neighbor of (272,276) needs P_278.
fac = [factorial(s) for s in range(N + 1)]

# U[k][s] = number of permutations of s with LIS <= k.
# For Gessel's Toeplitz determinant T_k(t), the adjacent-minor identity is
# T_{k-1} T_{k+1} = T_k (t T_k')' - t (T_k')^2.
# Extract [t^r] times (r!)^2 and pair i with r+1-i in the derivative terms.
U = [fac.copy() for _ in range(N + 2)]
U[0] = [1] + [0] * N
for r in range(1, N):
    c = [comb(r, i) for i in range(r + 1)]
    c2 = [v*v for v in c]
    h = r // 2
    delta = [(c[i] - c[i-1])**2 for i in range(1, h + 1)]
    for k in range(1, r + 1):
        a, b, e = U[k-1:k+2]
        rhs = sum(w*x*y for w, x, y in zip(c2, a[:r+1], e[r::-1]))
        inside = sum(w*x*y for w, x, y in
                     zip(delta, b[1:h+1], b[r:r-h:-1]))
        b[r+1] = rhs - inside

P = [[1]]
for s in range(1, N + 1):
    row = [0] + [U[k][s] - U[k-1][s] for k in range(1, s + 1)]
    assert min(row) == 0 and sum(row) == fac[s] and row[1] == row[-1] == 1
    assert U[2][s] == comb(2*s, s) // (s + 1)
    P.append(row)
assert P[8] == [0, 1, 1429, 14337, 17557, 6105, 841, 49, 1]
del U

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

def pack(row, w):
    return Z(int.from_bytes(b''.join(v.to_bytes(w, 'little') for v in row), 'little'))

def unpack(z, size, w):
    raw = int(z).to_bytes(size*w, 'little')
    return [int.from_bytes(raw[i:i+w], 'little') for i in range(0, len(raw), w)]

# No carries in a product: every coefficient is <= (N!)^2.
wide = ((fac[N]**2).bit_length() + 7) // 8
pwide = {s: pack(P[s], wide) for s in range(256, N + 1)}

@lru_cache(None)
def cut(a, b):
    return unpack(pwide[a]*pwide[b], a+b+1, wide)

records = []
scale = 10**9

def scaled(v):
    return v.numerator * scale // v.denominator

for gap in (2, 4):
    group = []
    for m in range(258, 273, 2):
        n = m + gap
        bll, bl, bc, br = [cut(m+j, n-j) for j in (-2, -1, 0, 1)]
        for d in range(2*m//3, 4*m//3 + 1):
            B, D = bc[d], bl[d] - bc[d]
            L = Fraction(bll[d] - bl[d], bl[d])
            R = Fraction(D, B)
            S = Fraction(bc[d] - br[d], br[d])
            group.append(((m,n,d), B, D, L, R, S))
            if D < 0:
                print("COUNTEREXAMPLE (m,n,d), B, full D:", (m,n,d), B, D, flush=True)
    lo = min(group, key=lambda e: e[4])
    hi = max(group, key=lambda e: e[4])
    dip = max(group, key=lambda e: min(e[3], e[5]) - e[4])
    print("gap, tested, positive, zero, negative, strict even dips, left>even>right:",
          gap, len(group), sum(e[2]>0 for e in group), sum(e[2]==0 for e in group),
          sum(e[2]<0 for e in group), sum(e[4]<min(e[3],e[5]) for e in group),
          sum(e[3]>e[4]>e[5] for e in group), flush=True)
    print("extreme D/B: (location, floor(10^9 ratio)):",
          (lo[0], scaled(lo[4])), (hi[0], scaled(hi[4])), flush=True)
    print("deepest dip diagnostic: location, floors of 10^9 times left/even/right margins:",
          dip[0], *map(scaled, dip[3:6]), flush=True)
    records.extend(group)

# F=P_even, O=P_odd, H=O/F, E=F-OH.  H=E I_odd has nonnegative
# coefficients. Evaluate x at a power of 256; the final unpacked E_s
# coefficients are <= s!, even though intermediate sums need not be.
M = 276
word = (fac[M].bit_length() + 7) // 8
p = [pack(row, word) for row in P[:M+1]]
H = {}
for s in range(1, M, 2):
    H[s] = p[s] - sum(p[j]*H[s-j] for j in range(2, s, 2))
    assert H[s] >= 0

# Independent scalar check at x=1 by direct indecomposable recurrence.
ind = [0]*(M+1)
even = [1] + [0]*M
for s in range(1, M+1):
    ind[s] = fac[s] - sum(ind[j]*fac[s-j] for j in range(1, s))
    if s % 2 == 0:
        even[s] = sum(ind[j]*even[s-j] for j in range(2, s+1, 2))

ewide = {}
for s in range(258, M+1, 2):
    enc = p[s] - sum(p[j]*H[s-j] for j in range(1, s, 2))
    row = unpack(enc, s+1, word)
    assert sum(row) == even[s] and all(a <= b for a,b in zip(row,P[s]))
    ewide[s] = pack(row, wide)

@lru_cache(None)
def all_even(a, b):
    return unpack(ewide[a]*ewide[b], a+b+1, wide)

for gap in (2,4):
    sector = []
    for key, B, D, L, R, S in records:
        m,n,d = key
        if n-m != gap:
            continue
        A = all_even(m,n)[d]
        assert 0 < A <= B
        sector.append((key, Fraction(A,B), Fraction(D+A,A)))
    least = min(sector, key=lambda e:e[2])
    print("gap, all-even A/B range (floors x 10^9), least (D+A)/A (location, floor x 10^9):",
          gap, scaled(min(e[1] for e in sector)), scaled(max(e[1] for e in sector)),
          least[0], scaled(least[2]), flush=True)

key, B, D, L, R, S = min(records, key=lambda e:e[4])
m,n,d = key
A = all_even(m,n)[d]
print("Global least relative margin, exact certificate:")
print("(m,n,d) =", key)
print("B =", B)
print("D =", D)
print("A =", A)
```
