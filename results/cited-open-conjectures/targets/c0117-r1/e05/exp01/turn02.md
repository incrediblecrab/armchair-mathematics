```python
from pathlib import Path
from math import comb, factorial, isqrt
from functools import lru_cache
from ctypes import (CDLL, c_char_p, c_int, c_long, c_ulong, c_void_p,
                    create_string_buffer, sizeof)
from ctypes.util import find_library
from time import monotonic
import json
import sys

start = monotonic()
N = 257
fac = [factorial(s) for s in range(N + 1)]
cache = Path("lis-exact-3ehpc4mn.json")
if cache.is_file():
    P = json.loads(cache.read_text())
else:
    U = [fac.copy() for _ in range(N + 1)]
    U[0] = [1] + [0]*N
    U[1] = [1]*(N + 1)
    for s in range(2, N):
        c = [comb(s, i) for i in range(s + 1)]
        sq = [v*v for v in c]
        h = s//2
        gap = [(c[i]-c[i-1])**2 for i in range(1, h+1)]
        for k in range(2, s+1):
            lo, mid, hi = U[k-1:k+2]
            mid[s+1] = (sum(w*a*b for w,a,b in zip(sq, lo, hi[s::-1]))
                        - sum(w*a*b for w,a,b in
                              zip(gap, mid[1:h+1], mid[s:s-h:-1])))
    P = [[1]] + [[0] + [U[k][s]-U[k-1][s] for k in range(1,s+1)]
                 for s in range(1,N+1)]
assert len(P) == N+1
for s in range(2, N+1):
    assert len(P[s]) == s+1 and sum(P[s]) == fac[s] and min(P[s][1:]) > 0
    assert P[s][2] == comb(2*s,s)//(s+1)-1 and P[s][-2] == (s-1)**2

splits = {}
for m in range(3, 257):
    prev = P[m-1]+[0]
    splits[m] = [(k, prev[k], prev[k-1], P[m][k]) for k in range(1,m+1)]

def failing_degrees(m, n):
    mask = 0
    for k,p,q,r in splits[m]:
        if n*p+q < r:
            last = n
        elif p > q:
            last = min(n, (r-1-(n+1)*q)//(p-q))
        else:
            continue
        if last > 0:
            mask |= ((1 << last)-1) << (k+1)
    return mask

def direct(a, b, d):
    return sum(P[a][i]*P[b][d-i]
               for i in range(max(1,d-b), min(a,d-1)+1))

# Independent literal endpoint test, including the strict-inequality boundary.
for m,n in [(3,3),(4,8),(4,9),(7,129),(7,296),(7,297),(91,137),(256,256)]:
    literal = 0
    for k,p,q,r in splits[m]:
        for ell in range(1,n+1):
            if min(ell*p+(n+1-ell)*q, n*p+q) < r:
                literal |= 1 << (k+ell)
    assert literal == failing_degrees(m,n)

# Exact Kronecker convolution. The base exceeds the entire coefficient sum
# of either product. GMP multiplies only nonnegative packed polynomials;
# individual coefficients are decoded before subtracting.
gmp = CDLL(find_library("gmp"))
word = sizeof(c_ulong)
assert sys.byteorder == "little"
assert c_int.in_dll(gmp, "__gmp_bits_per_limb").value == 8*word
mul = gmp.__gmpn_mul
mul.argtypes = [c_void_p, c_char_p, c_long, c_char_p, c_long]
mul.restype = c_ulong

@lru_cache(maxsize=384)
def packed(a, w):
    assert P[a][-1] == 1
    return b"".join(v.to_bytes(w,"little") for v in P[a][:-1]) + (1).to_bytes(word,"little")

def product(a,b,w):
    u,v = packed(a,w),packed(b,w)
    if len(u) < len(v):
        u,v = v,u
    buf = create_string_buffer(len(u)+len(v))
    mul(buf,u,len(u)//word,v,len(v)//word)
    return memoryview(buf.raw)

def digit(buf,d,w):
    return int.from_bytes(buf[d*w:(d+1)*w],"little")

def in_new_window(m,n,d):
    return 5 <= d <= m+n-17 and not (n-m <= 4 and d <= isqrt(16*n)+16)

pairs = full_pass = degrees = tested = zero = negative = new_tested = 0
smallest = smallest_new = first_negative = None
bands = [[0,0,0] for _ in range(4)]  # supported, endpoint-pass, convolved
for s in range(132,513):
    low, high = max(3,s-256), min(s//2,s-129)
    if low > high:
        continue
    bound = fac[low-1]*fac[s-low+1]
    w = 32*((bound.bit_length()+255)//256)
    prev_m, right = None, None
    checked_product = False
    for m in range(low,high+1):
        n = s-m
        mask = failing_degrees(m,n)
        assert not mask & ((1<<2)|(1<<s)) and mask.bit_length() <= s
        count = mask.bit_count()
        pairs += 1
        degrees += s-1
        tested += count
        band = bands[(n-129)//32]
        band[0] += s-1
        band[1] += s-1-count
        band[2] += count
        if not mask:
            full_pass += 1
            continue
        left = right if prev_m == m-1 else product(m-1,n+1,w)
        right = product(m,n,w)
        prev_m = m
        if not checked_product:
            for d in (2,3,s//2,s-1,s):
                assert digit(left,d,w) == direct(m-1,n+1,d)
                assert digit(right,d,w) == direct(m,n,d)
            checked_product = True
        while mask:
            bit = mask & -mask
            mask ^= bit
            d = bit.bit_length()-1
            lhs,rhs = digit(left,d,w),digit(right,d,w)
            delta = lhs-rhs
            if delta < 0:
                negative += 1
                if first_negative is None:
                    assert lhs == direct(m-1,n+1,d) and rhs == direct(m,n,d)
                    first_negative = (m,n,d,lhs,rhs,delta)
            elif delta == 0:
                zero += 1
            elif smallest is None or delta < smallest[0]:
                smallest = (delta,m,n,d)
            if in_new_window(m,n,d):
                new_tested += 1
                if smallest_new is None or delta < smallest_new[0]:
                    smallest_new = (delta,m,n,d)

assert pairs == sum(n-2 for n in range(129,257))
print("range 129<=n<=256, 3<=m<=n, 2<=d<=m+n")
print("pairs",pairs,"all-degree endpoint passes",full_pass)
print("supported degrees",degrees,"endpoint certified",degrees-tested,
      "exact convolutions",tested,"positive",tested-zero-negative,"zero",zero,"negative",negative)
print("by 32 consecutive n per band [supported, certified, convolved]:",bands)
print("least positive convolved (D,m,n,d):",smallest)
print("convolved outside previous low/tail/near-diagonal windows:",new_tested,
      "minimum (D,m,n,d):",smallest_new)
print("first negative (m,n,d,lhs,rhs,D):",first_negative)
print("failed endpoint example m=7,n=256,k=2,ell=1: endpoint minus target",
      P[6][2]+256*P[6][1]-P[7][2],"full D at d=3",direct(6,257,3)-direct(7,256,3))
print("seconds",round(monotonic()-start,2))
```
