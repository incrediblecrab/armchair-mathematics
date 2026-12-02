```python
from math import comb, factorial, isqrt
from importlib.util import find_spec
from ctypes.util import find_library
from pathlib import Path
from sympy import integer_nthroot

print("Arithmetic backends:", {p: find_spec(p) is not None for p in ("flint", "gmpy2", "numba")})
print("Native libraries:", {p: find_library(p) for p in ("gmp", "mpfr", "flint")})
print("Local table candidates:", [p.name for p in Path.cwd().iterdir()
      if p.suffix.lower() in {".gz", ".xz", ".zip", ".mat", ".csv", ".dat", ".npz", ".bz2", ".h5"}
      or any(t in p.name.lower() for t in ("bornemann", "lis_", "lis-", "probab"))])

def core(n):
    Q = 1 << 64
    c = isqrt(4*n*Q**2)
    h = int(integer_nthroot(n*Q**6, 6)[0])
    ceil = lambda x: -((-x)//Q)
    lo = ceil(Q//2+c-5*(h+1))
    hi = (Q//2+c+6*h)//Q
    assert lo == ceil(Q//2+c+1-5*h)
    assert hi == (Q//2+c+1+6*(h+1))//Q
    return lo, hi

def analyze(n, row):
    lo, hi = core(n)
    start = lo-6
    original = [row[k] for k in range(start, hi+7)]
    a = original
    assert all(x > 0 for x in a)
    print("n, core:", n, (lo, hi))
    for s in range(1, 7):
        squares = [b*b for b in a[1:-1]]
        products = [x*z for x,z in zip(a, a[2:])]
        a = [b2-ac for b2,ac in zip(squares, products)]
        start += 1
        worst = lo-start
        for i in range(worst+1, hi-start+1):
            if products[i]*squares[worst] > products[worst]*squares[i]:
                worst = i
        k = start+worst
        t = (k-0.5-2*n**0.5)/n**(1/6)
        neg = [start+i for i,v in enumerate(a) if v < 0]
        zeros = [start+i for i,v in enumerate(a) if v == 0]
        print("depth, weakest k, t, floor(10^9 AC/B^2), negative sites, zeros:",
              s, k, round(t,6), 10**9*products[worst]//squares[worst], neg, zeros)
        if neg:
            k = next((j for j in neg if lo <= j <= hi), neg[0])
            w = original[k-s-(lo-6):k+s+1-(lo-6)]
            print("Certificate (n,k,s), original window:", (n,k,s), w)
            for _ in range(s-1):
                w = [y*y-x*z for x,y,z in zip(w,w[1:],w[2:])]
            A,B,C = w
            print("Exact floor(10^12 AC/B^2), bit_length(AC-B^2):",
                  10**12*(A*C)//(B*B), (A*C-B*B).bit_length())
            break

# Rebuild the table with Bornemann (35): b[j] = 4^j (j!)^2 a_j.
# U[j] = (j!)^2 [z^j] f_l(z) counts LIS <= l, not LIS = l.
ns = (256, 264)
N = max(ns)
bin2 = [[comb(j,i)**2 for i in range(j+1)] for j in range(N+1)]
fac = [factorial(j) for j in range(N+1)]

def cumulative(l):
    b = [0]*(N+1)
    b[l+1] = l+1
    U = fac[:]
    for j in range(l+1,N+1):
        H = bin2[j]
        if j > l+1:
            v = 2*sum(i*(3*(j-i)-2)*H[i]*b[i]*b[j-i]
                      for i in range(l+1,j-l)) - (4*j-6)*j*j*b[j-1]
            b[j], rem = divmod(v, j*((j-1)**2-l*l))
            assert rem == 0
        v = j*j*U[j-1] - sum(H[i]*b[i]*U[j-i] for i in range(l+1,j+1))
        U[j], rem = divmod(v,j)
        assert rem == 0 and 0 < U[j] <= fac[j]
    return U

assert cumulative(2)[N] == comb(2*N,N)//(N+1)
rows = {n:{} for n in ns}
prev = None
for l in range(min(core(n)[0]-7 for n in ns), max(core(n)[1]+6 for n in ns)+1):
    U = cumulative(l)
    if prev is not None:
        for n in ns:
            rows[n][l] = U[n]-prev[n]
    prev = U
for n in ns:
    analyze(n, rows[n])
```
