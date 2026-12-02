```python
from math import comb, factorial
from time import monotonic
from ctypes import CDLL, POINTER, c_ulong, c_long, c_int, sizeof, string_at
from ctypes.util import find_library
import sys

start = monotonic()
N = 261
fac = [factorial(i) for i in range(N + 1)]
B = [[comb(i, j)**2 for j in range(i + 1)] for i in range(N + 1)]
P = [[0]*(i+1) for i in range(N+1)]
prev = [1] + [0]*N

def exact(x, y):
    q, r = divmod(x, y)
    assert r == 0
    return q

for l in range(1, N+1):
    h = [0]*(N+1)
    c = fac.copy()
    for j in range(l+1, N+1):
        if j == l+1:
            h[j] = j
        else:
            t = sum(m*(3*(j-1-m)+1)*B[j][m]*h[m]*h[j-m]
                    for m in range(l+1, j-l))
            h[j] = exact(2*t - (4*j-6)*j*j*h[j-1], j*((j-1)**2-l*l))
        c[j] = exact(j*j*c[j-1] - sum(B[j][m]*h[m]*c[j-m]
                     for m in range(l+1, j+1)), j)
    for n in range(l, N+1):
        P[n][l] = c[n] - prev[n]
    prev = c
assert all(sum(P[s]) == fac[s] and min(P[s][1:]) > 0 for s in range(1,N+1))

U = [None]
for s in range(1,N):
    row, u = [], 0
    for p, q in zip(P[s], P[s+1]):
        u += (s+1)*p - q
        row.append(u)
    assert u == 1 and all(p <= v <= s*p for p,v in zip(P[s],row))
    U.append(row)

def coef(p,q,d):
    return sum(p[i]*q[d-i] for i in range(max(0,d-len(q)+1),min(d+1,len(p))))

def cat(n):
    return comb(2*n,n)//(n+1)

for b in range(2,N):
    j3 = coef(P[b-1],U[b],3) - coef(U[b-1],P[b],3)
    assert j3 == 3*cat(b)-cat(b+1)-1
print("Adjacent degree-3 formula verified through",N-1,
      "; U3,U4 =", U[3], U[4], flush=True)

# Exact Kronecker products, using native GMP if available.
path = find_library("gmp")
lib = CDLL(path) if path else None
word = sizeof(c_ulong)
use_gmp = (lib is not None and sys.byteorder == "little"
           and c_int.in_dll(lib,"__gmp_bits_per_limb").value == 8*word)
if use_gmp:
    mul = lib.__gmpn_mul
    mul.argtypes = [POINTER(c_ulong), POINTER(c_ulong), c_long, POINTER(c_ulong), c_long]
    mul.restype = c_ulong

def pack(row,w):
    assert row[-1] == 1
    raw = b"".join(v.to_bytes(w,"little") for v in row[:-1]) + (1).to_bytes(word,"little")
    if use_gmp:
        return (c_ulong*(len(raw)//word)).from_buffer_copy(raw)
    return int.from_bytes(raw,"little")

def prod(short,long):
    if not use_gmp:
        return short*long
    n,m = len(long),len(short)
    assert n >= m
    out = (c_ulong*(n+m))()
    mul(out,long,n,short,m)
    return int.from_bytes(string_at(out,(n+m)*word),"little")

# Continue from the exact totals of the preceding run.
pairs, degrees = 16290, 2948490
neg, badpairs, maxgap = [4735,0,0], [976,0,0], [8,0,0]
minfull = [None,None]

def sweep():
    global pairs, degrees
    for lo in range(182,N,8):
        hi = min(lo+7,N-1)
        w = word*(( (2*(hi+1)*fac[hi]**2).bit_length()+8*word-1)//(8*word))
        bits = 8*w
        half = 1 << (bits-1)
        mask = 2*half-1
        guard = int.from_bytes(half.to_bytes(w,"little")*(2*hi+2),"little")
        A = [None]+[pack(P[s],w) for s in range(1,hi+1)]
        V = [None]+[pack(U[s],w) for s in range(1,hi+1)]
        for b in range(lo,hi+1):
            if monotonic()-start > 267:
                print("checkpoint through",b-1,pairs,degrees,neg,badpairs,maxgap,flush=True)
                return
            for a in range(1,b):
                j = prod(A[a],V[b])-prod(V[a],A[b])
                k = (b-a)*prod(A[a],A[b])-j
                full = k+(j << bits)
                signs = [guard & ~(guard+v) for v in (j,k,full)]
                pairs += 1
                degrees += a+b-1
                for i,bad in enumerate(signs):
                    if bad:
                        neg[i] += bad.bit_count()
                        badpairs[i] += 1
                        maxgap[i] = max(maxgap[i],b-a)
                if signs[2]:
                    e = ((signs[2] & -signs[2]).bit_length()-1)//bits
                    print("FULL COUNTEREXAMPLE a,b,d,lhs,rhs =",a,b,e,
                          coef(P[a],P[b+1],e),coef(P[a+1],P[b],e),flush=True)
                    return
                bad = signs[0] | signs[1]
                while bad:
                    bit = bad & -bad
                    d = (bit.bit_length()-1)//bits
                    bad ^= bit
                    for shift in (0,1):
                        e = d+shift
                        diff = coef(P[a],P[b+1],e)-coef(P[a+1],P[b],e)
                        assert diff == (((guard+full) >> (bits*e)) & mask)-half
                        rec = (diff,a,b,e)
                        if minfull[shift] is None or rec < minfull[shift]:
                            minfull[shift] = rec
            if b in (192,208,224,240,256,257,260):
                print("through",b,"pairs/degrees",pairs,degrees,"negative coefficients",neg,
                      "affected pairs",badpairs,"largest failing gaps",maxgap,flush=True)
    print("Minimum target at each failing degree and its successor, for b>=182:",minfull)

sweep()
```
