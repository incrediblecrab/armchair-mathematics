```python
from math import factorial, isqrt
from fractions import Fraction
import ctypes as C
from ctypes.util import find_library
import numpy as np
from sympy import prevprime

# Kronecker substitution: each ordinary convolution coefficient fits in
# one signed 64-bit word. GMP accelerates the multiplication, not the CRT.
lib = find_library("gmp")
if lib:
    gmp = C.CDLL(lib)
    class Z(C.Structure):
        _fields_ = [("alloc", C.c_int), ("size", C.c_int), ("data", C.c_void_p)]
    vp, sz, ci = C.c_void_p, C.c_size_t, C.c_int
    def fun(name, restype, *args):
        f = getattr(gmp, "__gmpz_" + name)
        f.argtypes, f.restype = args, restype
        return f
    init = fun("init", None, vp)
    clear = fun("clear", None, vp)
    imp = fun("import", None, vp, sz, ci, sz, ci, sz, vp)
    mul = fun("mul", None, vp, vp, vp)
    exp = fun("export", vp, vp, vp, ci, sz, ci, sz, vp)
    zs = [Z(), Z(), Z()]
    z0, z1, z2 = map(C.byref, zs)
    for z in (z0, z1, z2):
        init(z)

def conv(x, y):
    if not lib or min(len(x), len(y)) < 80:
        return np.convolve(x, y)
    imp(z0, len(x), -1, 8, 0, 0, x.ctypes.data)
    if x is y:
        mul(z2, z0, z0)
    else:
        imp(z1, len(y), -1, 8, 0, 0, y.ctypes.data)
        mul(z2, z0, z1)
    out = np.zeros(len(x) + len(y) - 1, dtype=np.int64)
    exp(out.ctypes.data, None, -1, 8, 0, 0, z2)
    return out

def quotient(b, a, p):
    if len(a) == 1:
        return b
    u = np.ones(1, dtype=np.int64)
    while len(u) < len(b):
        k, h = len(u), min(2*len(u), len(b))
        err = conv(a[:h], u)[k:h] % p
        u = np.concatenate((u, (-conv(err, u)[:h-k]) % p))
    return conv(b, u)[:len(b)] % p

ms = [16] + list(range(23, 37 if lib else 31))
N = max(ms)**2
J = 67 if max(ms) == 36 else 51
S = 10**24
ns = [m*m for m in ms]
facn = {n: factorial(n) for n in ns}
H = {n: {q: [0]*(J+1) for q in (1,2,3)} for n in ns}
idx = np.arange(N+2, dtype=np.int64)
cross_data, band_data = [], []

def record(n, j, k, dest):
    h = H[n]
    gaps = []
    for q in (3, 2, 1):
        a,b,c = h[q][k-1:k+2]
        gaps.append(b*b-a*c)
    raw = [Fraction(d, h[1][k]**2) for d in gaps]
    rel = [Fraction(d, h[q][k]**2) for q,d in zip((3,2,1),gaps)]
    dest.append((n,j,k,raw,rel))
    if gaps[-1] < 0:
        print("COUNTEREXAMPLE n,k,P_minus,P_center,P_plus,D:",
              n,k,*h[1][k-1:k+2],gaps[-1],flush=True)

def report_row(n):
    h = H[n]
    assert all(0 <= h[3][k] <= h[2][k] <= h[1][k] <= facn[n]
               for k in range(1,J+1))
    j = next(k for k in range(2,J) if 2*h[3][k] < h[1][k])
    assert 2*h[3][1] >= h[1][1]
    for k in (j-1,j):
        record(n,j,k,cross_data)
    if n == 529:
        assert j == 30 and S*cross_data[-1][3][-1]//1 == 547204215461857281156383
    print("n,j; floors 10^8 triple-tie share at j-1,j; "
          "floors 10^8 actual relative gap at j-1,j:",
          n, j, [10**8*h[3][k]//h[1][k] for k in (j-1,j)],
          [10**8*t[3][-1]//1 for t in cross_data[-2:]], flush=True)
    r = isqrt(isqrt(n))
    if r**4 == n:
        for k in range(2*r*r-3*r, 2*r*r-r+1):
            record(n,j,k,band_data)

def summary(label, data):
    print(label, "number of (n,k):", len(data))
    for pos,name in ((3,"D_q/H_1^2"),(4,"D_q/H_q^2")):
        print(name, "strictly increases / strictly decreases on restoring q=3,2,1:",
              sum(t[pos][0]<t[pos][1]<t[pos][2] for t in data),
              sum(t[pos][0]>t[pos][1]>t[pos][2] for t in data))
        for i,q in enumerate((3,2,1)):
            t = min(data,key=lambda t:t[pos][i])
            print("q, weakest n,k, floor(10^24 ratio):",
                  q,t[0],t[2], S*t[pos][i]//1)
    for n in sorted({t[0] for t in data}):
        rows = [t for t in data if t[0]==n]
        if label == "fourth-power band" or n == max(ns):
            t = min(rows,key=lambda t:t[3][-1])
            print("n, weakest actual k, floors 10^24 relative gaps (q=3,2,1):",
                  n,t[2],[S*r//1 for r in t[4]])
    print(flush=True)

# Normalized Hankel determinants:
# tau_j = z^(q*j+binom(j,2)) c_j G_j, G_j(0)=1.
# tau_(j+1)tau_(j-1) = tau_j theta^2 tau_j - (theta tau_j)^2.
M, p, num = 1, 1 << 26, 0
remaining = ns.copy()
while remaining:
    p = int(prevprime(p))
    assert p > N+3 and (N+2)*(p-1)**2 < 2**63
    invM = pow(M,-1,p)
    fac = [1]*(N+4)
    for i in range(1,len(fac)):
        fac[i] = fac[i-1]*i % p
    ifac = [1]*len(fac)
    ifac[-1] = pow(fac[-1],-1,p)
    for i in range(len(fac)-1,0,-1):
        ifac[i-1] = ifac[i]*i % p
    for q in (1,2,3):
        a = np.ones(1,dtype=np.int64)
        f = np.array([pow(fac[q]*ifac[q+i]%p,2,p)
                      for i in range(N-q+1)],dtype=np.int64)
        c = ifac[q]**2 % p
        for j in range(1,J+1):
            assert f[0] == 1
            for n in remaining:
                if n >= q*j:
                    res = fac[n]**2*c*int(f[n-q*j]) % p
                    row = H[n][q]
                    row[j] += M*((res-row[j])*invM % p)
            if j < J:
                L = N-q*(j+1)+1
                u = f[:L+1]
                v = idx[:len(u)]*u % p
                w = idx[:len(u)]*v % p
                b = (conv(u,w)[1:L+1]-conv(v,v)[1:L+1]) % p
                b = b*pow((j+q)*pow(j,-1,p)%p,2,p) % p
                a,f = f,quotient(b,a,p)
                c = c*pow(fac[j]*ifac[j+q]%p,2,p) % p
    M *= p
    num += 1
    for n in remaining[:]:
        if M > facn[n]:
            report_row(n)
            remaining.remove(n)

print("largest n, prime count, CRT and factorial bit lengths:",
      N,num,M.bit_length(),facn[N].bit_length())
summary("triple-tie crossover",cross_data)
summary("fourth-power band",band_data)
if lib:
    for z in (z0,z1,z2):
        clear(z)
```
