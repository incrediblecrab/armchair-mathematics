```python
import ctypes as C
from ctypes.util import find_library
from math import factorial, gcd
from time import monotonic
import sys

N, J = 1024, 128
H = N + J
fac = [1]
for r in range(1, H + 1):
    fac.append(fac[-1] * r)

# One modulus, larger than every cumulative count. Require all series
# denominators to be units. A limb-aligned exponent permits fast reduction.
b = 64 * ((fac[N].bit_length() + 63) // 64)
while gcd(fac[H], (1 << b) + 1) != 1:
    b += 64
B = 1 << b
mod = B + 1
mask = B - 1
assert mod > fac[N]
assert sys.byteorder == "little"
gmp = C.CDLL(find_library("gmp"))
limb_bits = C.c_int.in_dll(gmp, "__gmp_bits_per_limb").value
assert limb_bits == 64
gmul, gsqr = gmp.__gmpn_mul, gmp.__gmpn_sqr
gmul.argtypes = [C.c_void_p, C.c_void_p, C.c_long, C.c_void_p, C.c_long]
gmul.restype = C.c_ulong
gsqr.argtypes = [C.c_void_p, C.c_void_p, C.c_long]
gsqr.restype = None
W = (2*b + 64)//8
assert H + 1 < 1 << 64

def red(x):
    y = (x & mask) - ((x >> b) & mask) + (x >> (2*b))
    if y < 0:
        return y + mod
    return y - mod if y >= mod else y

def pack(a):
    s = b"".join(x.to_bytes(W, "little") for x in a)
    return s[:(len(a)-1)*W + b//8 + 8]

def product(a, c, lo, hi):
    # Return exactly [lo,hi) of the product. Guard bits rule out carries
    # between slots, including in the unreturned high part.
    if lo == hi:
        return []
    square = a is c
    if len(a) > hi:
        a = a[:hi]
    if square:
        c = a
    elif len(c) > hi:
        c = c[:hi]
    if min(len(a), len(c)) <= 3:
        if len(a) > len(c):
            a,c = c,a
        return [red(sum(a[i]*c[t-i] for i in range(max(0,t+1-len(c)),
                                                     min(t+1,len(a)))))
                for t in range(lo,hi)]
    x = pack(a)
    y = x if square else pack(c)
    if len(y) > len(x):
        x,y = y,x
    buf = C.create_string_buffer(len(x) + len(y))
    if square:
        gsqr(buf,x,len(x)//8)
    else:
        gmul(buf,x,len(x)//8,y,len(y)//8)
    v = memoryview(buf).cast("B")
    return [red(int.from_bytes(v[t*W:(t+1)*W],"little")) for t in range(lo,hi)]

invfac = [0]*(H+1)
invfac[H] = pow(fac[H], -1, mod)
for r in range(H, 0, -1):
    invfac[r-1] = r*invfac[r] % mod
expneg = [x if r%2 == 0 else (-x)%mod for r,x in enumerate(invfac)]
weights = [red((f%mod)**2) for f in fac[:N+1]]

def inverse_prefix(a, m, known):
    sizes = []
    t = m
    while t > known:
        sizes.append(t)
        t = (t+1)//2
    v = expneg[:t]
    for h in reversed(sizes):
        s = len(v)
        err = product(a[:h],v,s,h)
        high = product(err,v[:h-s],0,h-s)
        v += [mod-x if x else 0 for x in high]
    return v

def quotient(u, a, known):
    m = len(u)
    h = (m+1)//2
    s = m-h
    v = inverse_prefix(a,h,known)
    q = product(u[:h],v,0,h)
    aq = product(a[:m],q,h,m)
    err = [(x-y)%mod for x,y in zip(u[h:],aq)]
    return q + product(err,v[:s],0,s)

start = monotonic()
prev = [1]+[0]*H
cur = [red(x*x) for x in invfac]
cumul = [1]*(N+1)
L = None
M = [0]+[1]*N
best = {}
checked = [0,0]
band = [0,0]
zeros = [0,0]
sys.set_int_max_str_digits(0)
print("modulus = 2**%d + 1; starting degree %d" % (b,H), flush=True)

for j in range(1,J):
    m = len(cur)-1
    deriv = [(r*cur[r])%mod for r in range(1,m+1)]
    radial = [(r*x)%mod for r,x in enumerate(deriv,1)]
    u = product(cur[:m],radial,0,m)
    sq = product(deriv,deriv,0,m-1)
    u[1:] = [(x-y)%mod for x,y in zip(u[1:],sq)]
    nxt = u if j == 1 else quotient(u,prev,j)
    assert nxt[:j+2] == invfac[:j+2]
    cc = [red(x*y) for x,y in zip(nxt,weights)]
    R = [x-y for x,y in zip(cc,cumul)]
    assert R[j+1] == 1 and all(0 <= x <= f for x,f in zip(cc,fac))
    if L is not None:
        for n in range(j+1,N+1):
            block = int(n > 256)
            lr = L[n]*R[n]
            assert lr > 0 and M[n] > 0
            d = M[n]**2 - lr
            checked[block] += 1
            if d < 0:
                print("NEGATIVE requiring independent check:",n,j,L[n],M[n],R[n],d,flush=True)
                raise SystemExit
            zeros[block] += d == 0
            if 4*n <= j*j <= 15*n:
                band[block] += 1
                old = best.get(block)
                if old is None or d*old[1] < old[0]*lr:
                    best[block] = d,lr,n,j
    prev,cur = cur,nxt
    cumul,L,M = cc,M,R
    if j in (2,8,16,32,48,64,80,96,112,127):
        print("through k",j,"seconds",round(monotonic()-start,1),
              "checks",checked,"equalities",zeros,"band",band,
              "band minima [(n,k,floor(1e15*D/LR))]",
              [(v[2],v[3],10**15*v[0]//v[1]) for v in best.values()],flush=True)

assert checked[1] == 768*126
assert best[0][2:] == (256,61) and 10**15*best[0][0]//best[0][1] == 43781775178202
a,c = best[0],best[1]
d,lr,n,k = a if a[0]*c[1] <= c[0]*a[1] else c
g = gcd(d,lr)
print("combined with run 1:",32385+checked[1],"interiors;",5094+band[1],"in band")
print("global minimizer",n,k,"floor(10**40 * D/LR)",10**40*d//lr)
print("exact reduced minimum numerator:",d//g)
print("exact reduced minimum denominator:",lr//g)
```
