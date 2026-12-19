```python
from math import comb, factorial
from bisect import bisect_left
from itertools import permutations
from struct import Struct
from time import monotonic

try:
    from gmpy2 import mpz as PackedInt
except ImportError:
    PackedInt = int

start = monotonic()
N = 193
fac = [factorial(i) for i in range(2*N + 1)]
A = [[0]*(s+1) for s in range(N+1)]
A[0][0] = 1
for s in range(1, N+1):
    A[s][1] = 1

# For Gessel's determinant F_k(t) = sum_s u_k(s)t^s/(s!)^2,
# the Jacobi identity gives F_{k-1}F_{k+1} = F_k(t F_k')' - t(F_k')^2.
# Pairing terms i and j+1-i on the right gives the weights Q[j][i].
C, Q = [], []
for j in range(2*N):
    c = [comb(j, i) for i in range(j+1)]
    C.append([v*v for v in c])
    Q.append([(c[i] - (c[i-1] if i else 0))**2 for i in range(j//2 + 1)])

prev, cur = [1] + [0]*(2*N), [1]*(2*N)
for k in range(1, N):
    nxt = fac[:k+2]  # u_{k+1}(s) = s! through s=k+1
    for j in range(k+2, 2*N-k):
        rhs = sum(w*cur[i]*cur[j+1-i] for i, w in enumerate(Q[j]))
        known = sum(C[j][i]*prev[i]*nxt[j-i] for i in range(1, j+1))
        nxt.append(rhs-known)
    for s in range(k+1, N+1):
        A[s][k+1] = nxt[s]-cur[s]
    prev, cur = cur, nxt

for s in range(1, N+1):
    assert min(A[s][1:]) > 0 and sum(A[s]) == fac[s]
    assert A[s][1] == A[s][s] == 1
    if s >= 2:
        assert A[s][2] == comb(2*s, s)//(s+1)-1
        assert A[s][s-1] == (s-1)**2
for s in range(1, 9):
    direct = [0]*(s+1)
    for p in permutations(range(s)):
        tails = []
        for v in p:
            i = bisect_left(tails, v)
            if i == len(tails):
                tails.append(v)
            else:
                tails[i] = v
        direct[len(tails)] += 1
    assert direct == A[s]
print("Exact rows through", N, "ready; seconds", round(monotonic()-start, 2), flush=True)

def scan(lo, hi, bound_index):
    w = ((2*fac[bound_index]**2).bit_length()+7)//8
    half = 1 << (8*w-1)
    assert half > fac[hi+1]**2
    mid = half.to_bytes(w, "little")
    packed = [
        PackedInt(int.from_bytes(b"".join(v.to_bytes(w, "little") for v in row), "little"))
        for row in A[:hi+2]
    ]
    unpack = Struct(f"{w}s").iter_unpack
    pairs = positive = odd_positive = offdiag_positive = endpoints = 0
    zeros = []
    best_middle = None
    for t in range(lo+3, 2*hi+1):
        first, last = max(lo, (t+1)//2), min(hi, t-3)
        if first > last:
            continue
        bias = PackedInt(int.from_bytes(mid*(t+1), "little"))
        right = packed[t-first]*packed[first]
        for n in range(first, last+1):
            m = t-n
            left = packed[m-1]*packed[n+1]
            raw = int(left-right+bias).to_bytes((t+1)*w, "little")
            digits = [int.from_bytes(chunk, "little")-half for (chunk,) in unpack(raw)]
            assert digits[0] == digits[1] == digits[2] == digits[t] == 0
            assert digits[t-1] == 2*(n-m+1)
            assert sum(digits) == fac[m-1]*fac[n+1]-fac[m]*fac[n]
            pairs += 1
            endpoints += 2
            for d in range(3, t):
                v = digits[d]
                if v < 0:
                    def convolution(a, b):
                        return sum(A[a][i]*A[b][d-i]
                                   for i in range(max(1, d-b), min(a, d-1)+1))
                    L, R = convolution(m-1, n+1), convolution(m, n)
                    assert L-R == v
                    print("NEGATIVE: m,n,d,L,R,D =", m, n, d, L, R, v, flush=True)
                    return False
                if v == 0:
                    zeros.append((m,n,d))
                else:
                    positive += 1
                    odd_positive += d % 2
                    offdiag_positive += m != n
            # Exclude both degrees with known strict boundary formulas.
            if m < n and t >= 6:
                v = min(digits[4:t-1])
                entry = (v, m, n, digits.index(v, 4, t-1))
                if best_middle is None or entry < best_middle:
                    best_middle = entry
            right = left
    print(dict(n_range=(lo,hi), base_bits=8*w, pairs=pairs,
               interior_positive=positive, odd_positive=odd_positive,
               offdiagonal_positive=offdiag_positive, endpoint_zeros=endpoints,
               interior_zeros=zeros, least_offdiagonal_middle_D_m_n_d=best_middle,
               elapsed_seconds=round(monotonic()-start, 2)), flush=True)
    return True

for band in [(3,45,129), (46,128,129), (129,192,193)]:
    if not scan(*band):
        break
```
