```python
from math import comb, factorial, isqrt
from sympy import integer_nthroot, nextprime
from ctypes import CDLL, c_int, c_long, c_void_p, create_string_buffer
from ctypes.util import find_library
from time import monotonic
import sys

# Extend the same window search to every intervening n, not just larger seeds.
N, T = 1024, 12
ns = range(384, N + 1)
def window(n):
    s = 1 << 64
    a = isqrt(n*s*s)
    b = a + (a*a != n*s*s)
    c, exact = integer_nthroot(n*s**6, 6)
    e = c + (not exact)
    lo, hi = -((5*e-2*a)//s), (2*b+2*e)//s
    assert (lo, hi) == (-((5*c-2*b)//s), (2*a+2*c)//s)
    return lo, hi

windows = {n:window(n) for n in ns}
K = max(hi for lo,hi in windows.values()) + T
M = N + K - 1
F = [factorial(i) for i in range(M+1)]

# Work modulo 2^p-1 > N!. Primality of the modulus is unnecessary:
# for each prime divisor, 2 has order p, so that divisor exceeds p > M.
p = int(nextprime(max(M, F[N].bit_length())))
mod = (1 << p)-1
def red(x):
    x = (x & mod) + (x >> p)
    x = (x & mod) + (x >> p)
    return x-mod if x >= mod else x

# Carry-free Kronecker substitution with native GMP integer multiplication.
lib = CDLL(find_library("gmp") or "libgmp.so.10")
assert sys.byteorder == "little" and c_int.in_dll(lib,"__gmp_bits_per_limb").value == 64
mul = lib.__gmpn_mul
mul.argtypes = [c_void_p,c_void_p,c_long,c_void_p,c_long]
sqr = lib.__gmpn_sqr
sqr.argtypes = [c_void_p,c_void_p,c_long]
sqr.restype = None
W = 8*((2*p+(M+1).bit_length()+63)//64)
def conv(a,b,m):
    same = a is b
    a = a[:m]
    b = a if same else b[:m]
    if len(a) < len(b):
        a,b = b,a
    def pack(v):
        return b"".join(z.to_bytes(W,"little") for z in v)
    A = pack(a)
    out = create_string_buffer(W*(len(a)+len(b)))
    if same:
        sqr(out,A,len(A)//8)
    else:
        B = pack(b)
        mul(out,A,len(A)//8,B,len(B)//8)
    v = memoryview(out).cast("B")
    lim = min(m,len(a)+len(b)-1)
    return [red(int.from_bytes(v[i*W:(i+1)*W],"little")) for i in range(lim)] + [0]*(m-lim)

ivf = [0]*(M+1)
ivf[M] = pow(F[M],-1,mod)
for j in range(M,0,-1):
    ivf[j-1] = red(ivf[j]*j)
negexp = [v if j%2==0 else (-v)%mod for j,v in enumerate(ivf)]
def inv_series(a,r,m):
    # D_(r-1) agrees with exp(s) through degree r-1.
    g = negexp[:r]
    while len(g) < m:
        t = len(g)
        u = min(2*t,m)
        err = conv(a,g,u)[t:]
        corr = conv(err,g,u-t)
        g.extend(mod-z if z else 0 for z in corr)
    return g

start = monotonic()
prev = [1]+[0]*M
cur = [red(v*v) for v in ivf]
scale = {n:red(F[n]*F[n]) for n in ns}
rows = {n:[0,1] for n in ns}
for r in range(1,K):
    m = len(cur)-1
    der = [red(j*cur[j]) for j in range(1,m+1)]
    radial = [red(j*der[j-1]) for j in range(1,m+1)]
    a = conv(cur,radial,m)
    b = conv(der,der,m-1)
    a[1:] = [(x-y)%mod for x,y in zip(a[1:],b)]
    nxt = a if r==1 else conv(a,inv_series(prev,r,m),m)
    assert nxt[:r+2] == ivf[:r+2]
    for n in ns:
        z = red(((nxt[n]-cur[n])%mod)*scale[n])
        assert 0 < z <= F[n]
        rows[n].append(z)
    if r==1:
        assert all(rows[n][2] == comb(2*n,n)//(n+1)-1 for n in ns)
    prev,cur = cur,nxt
    if r%20==0 or r+1==K:
        print("exact counts through k",r+1,"seconds",round(monotonic()-start,1),flush=True)

S = 1 << 768
up = lambda a,b: -((-a)//b)
sites = [[] for _ in range(T)]
for n in ns:
    lo,hi = windows[n]
    row = rows[n]
    Q = {}
    for k in range(lo-T+1,hi+T):
        a,b = S*row[k-1]*row[k+1],row[k]**2
        Q[k] = (a//b,up(a,b))
    for d in range(1,T+1):
        for k,(l,h) in Q.items():
            if h >= S:
                stencil = row[k-d:k+d+1]
                a = stencil[:]
                for _ in range(d):
                    a = [y*y-x*z for x,y,z in zip(a,a[1:],a[2:])]
                print("threshold: n,k,d,window",n,k,d,(lo,hi),"inputs",stencil,
                      "exact result in hex",hex(a[0]))
                raise SystemExit
            if lo <= k <= hi:
                sites[d-1].append((l,h,n,k))
        if d < T:
            R = {}
            for k in range(lo-T+d+1,hi+T-d):
                l,h = Q[k]
                al,ah = Q[k-1]
                bl,bh = Q[k+1]
                R[k] = (l*l*(S-ah)*(S-bh)//(S*(S-l)**2),
                        up(h*h*(S-al)*(S-bl),S*(S-h)**2))
            Q = R

def summarize(v):
    l,h,n,k = max(v,key=lambda x:x[0])
    unique = all(H < l for L,H,i,j in v if (i,j)!=(n,k))
    return (n,k,unique,((S-h)*10**12//S,up((S-l)*10**12,S)))
print("All positive; sites per depth:",[len(v) for v in sites])
for d,v in enumerate(sites,1):
    print("depth, unique minimum margin site and enclosure / 10^12:",d,summarize(v))
for n in (384,512,640,768,896,1024):
    print("depth 5, n, window, result:",n,windows[n],summarize([s for s in sites[4] if s[2]==n]))
```
