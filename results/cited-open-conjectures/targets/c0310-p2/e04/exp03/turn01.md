```python
from math import factorial, comb, prod
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from importlib.util import find_spec
from ctypes.util import find_library
print("arithmetic backends:", {m: bool(find_spec(m)) for m in ("flint", "gmpy2")},
      "libgmp:", bool(find_library("gmp")), flush=True)

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

def partitions(n, slots, cap):
    if not slots:
        if not n:
            yield ()
        return
    for a in range(min(n, cap), (n + slots - 1)//slots - 1, -1):
        for tail in partitions(n-a, slots-1, a):
            yield (a,) + tail

def fixed(r, s):
    K = 16
    D = r*s + r*(r-1) + 18
    nmax = s + 2*(r-1) + 18
    # Each absolute minor coefficient is <= r! (nmax+1)^D.
    w = (2*factorial(r)*(nmax+1)**D).bit_length()+1
    B = Z(1) << w
    modulus = B**(K+1)
    mask = modulus-1
    fac = [factorial(n) for n in range(nmax+1)]
    def val2(x):
        return (x & -x).bit_length()-1
    f, g = [], []
    for n in range(nmax+1):
        e = val2(fac[n])
        guard = (modulus << e)-1
        z = Z(1)
        for h in range(1, n+1):
            z = (z*(n+1-h+(B*h))) & guard
        f.append(z & mask)
        g.append(((z >> e)*pow(Z(fac[n] >> e), -1, modulus)) & mask)
    # g[n] = f_n(B)/n! in the 2-adic integers. Row and column
    # scaling makes every leading pivot odd (in fact 1 modulo 2).
    A = [[(comb(s+j+i, i)*g[s+j+i]) & mask for j in range(r+18)]
         for i in range(r)]
    detbase = Z(1)
    for h in range(r):
        p = A[h][h]
        assert p & 1
        detbase = (detbase*p) & mask
        inv = pow(p, -1, modulus)
        A[h][h:] = [(x*inv) & mask for x in A[h][h:]]
        for i in range(r):
            if i != h:
                v = A[i][h]
                A[i][h:] = [(x-v*y) & mask for x,y in zip(A[i][h:], A[h][h:])]
    @lru_cache(None)
    def det(q, t):
        if not q:
            return Z(1)
        return sum((-1)**i*A[q[0]][j]*det(q[1:], t[:i]+t[i+1:])
                   for i,j in enumerate(t)) & mask
    counts = [0,0,0]
    lo = hi = example = None
    nshape = 0
    for lam in partitions(18,r,18):
        j = tuple(v+lam[r-1-v] for v in range(r))
        J = tuple(s+x for x in j)
        q = tuple(i for i in range(r) if i not in j)
        t = tuple(i for i in j if i >= r)
        m = len(q)
        sign = (-1)**(sum(q)+sum(range(r-m,r)))
        scale = prod(fac[x] for x in J)*prod(fac[:r])
        z = (sign*detbase*det(q,t)*scale) & mask
        cs = []
        for k in range(K+1):
            a = z & (B-1)
            if a >= B//2:
                a -= B
            cs.append(int(a))
            z = (z-a) >> w
        edge = prod(fac[x] for x in J)*prod(y-x for x,y in combinations(J,2))
        assert cs[0] == edge
        nshape += 1
        for k in range(2,K+1):
            a = cs[k]
            counts[(a>0)-(a<0)+1] += 1
            if a < 0:
                print("NEGATIVE", r,s,J,D,k,a, flush=True)
                return
        diag = Z(1)
        for v,x in enumerate(J):
            diag = (diag*f[v+x]) & mask
        d0 = prod(fac[v+x] for v,x in enumerate(J))
        d16 = int(diag >> (w*K))
        ratio = Fraction(cs[K]*d0,edge*d16)
        obs = (ratio,lam)
        if lo is None or obs < lo: lo = obs
        if hi is None or obs > hi: hi = obs
        if example is None:
            example = (J,2,cs[2])
    print("fixed",r,s,"D",D,"shapes",nshape,"signs(-,0,+)",counts,
          "floor(1e6*R16/R0) extrema",
          [(int(x*10**6),l) for x,l in (lo,hi)],
          "example" if s==0 and r==6 else "",
          example if s==0 and r==6 else "", flush=True)

for r in (6,8):
    for s in (0,32):
        fixed(r,s)
```
