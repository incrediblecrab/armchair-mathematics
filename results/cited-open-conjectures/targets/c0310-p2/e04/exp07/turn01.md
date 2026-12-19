```python
from math import comb, factorial, prod
from fractions import Fraction
from time import perf_counter
from importlib.util import find_spec
from ctypes.util import find_library

print("backends:", {s: bool(find_spec(s)) for s in ("flint", "gmpy2")},
      "native GMP:", find_library("gmp"), flush=True)

if find_spec("flint"):
    from flint import fmpz_mat
    def det(A):
        return int(fmpz_mat(A).det())
else:
    if find_spec("gmpy2"):
        from gmpy2 import mpz as Int
    else:
        Int = int
    def det(A):
        A = [list(map(Int, row)) for row in A]
        n, sign, prev = len(A), 1, 1
        for i in range(n-1):
            if not A[i][i]:
                p = next((p for p in range(i+1, n) if A[p][i]), None)
                if p is None:
                    return 0
                A[i], A[p] = A[p], A[i]
                sign = -sign
            pivot = A[i][i]
            row = A[i][i+1:]
            for j in range(i+1, n):
                x = A[j][i]
                A[j][i+1:] = [(pivot*u-x*v)//prev for u,v in zip(A[j][i+1:], row)]
            prev = pivot
        return int(sign*A[-1][-1])

def columns(m, g, p):
    return [2*(m+v+g*(v >= 2*m)) + (p <= v < p+m) for v in range(4*m)]

def setup(m, g):
    r = 4*m
    Js = [columns(m,g,p) for p in range(0,r,m)]
    D = sum(range(r)) + sum(Js[0])
    assert all(sum(J)+sum(range(r)) == D and all(i<j for i,j in zip(J,J[1:])) for J in Js)
    K = (D-m)//2
    assert 2*K+m == D
    N = max(max(J) for J in Js)+r-1
    pairs = [[(h*(n+1-h),(n+1-2*h)**2) for h in range(1,n//2+1)] for n in range(N+1)]
    return Js,D,K,pairs

def values(m, Js, pairs, z):
    T = [(n//2+1 if n%2 else 1)*prod(a+b*z for a,b in pairs[n]) for n in range(len(pairs))]
    return [det([[T[i+j] for j in J] for i in range(4*m)]) for J in Js]

def interpolate(y):
    d, fac = [], 1
    for i in range(len(y)):
        if i:
            fac *= i
        q, rem = divmod(y[0],fac)
        assert not rem
        d.append(q)
        y = [v-u for u,v in zip(y,y[1:])]
    pol = []
    for i in reversed(range(len(d))):
        pol = [u-i*v for u,v in zip([d[i]]+pol, pol+[0])]
    return pol

def run_group(m,g):
    Js,D,K,pairs = setup(m,g)
    grid = list(zip(*(values(m,Js,pairs,z) for z in range(K+1))))
    bands, top = [], []
    for p,(J,y) in enumerate(zip(Js,grid)):
        G = interpolate(y)
        assert G[0] == prod(map(factorial,J))*prod(b-a for v,b in enumerate(J) for a in J[:v])
        assert sum(q << (D-2*h) for h,q in enumerate(G)) == det(
            [[(i+j+1)**(i+j) for j in J] for i in range(4*m)])
        band = [sum(q*comb(D-2*h,k-h) for h,q in enumerate(G)) for k in range(K,D//2+1)]
        bands.append(band)
        top.append(G[-1])
        if (m,g,p*m)==(2,0,2):
            print("anchor J,D,K,gamma_K,band:",J,D,K,G[-1],band,flush=True)
        for k,c in enumerate(band,K):
            if c<=0:
                print("NONPOSITIVE",m,g,p*m,J,D,k,c,flush=True)
    by_k = list(zip(*bands))
    print("m,g,D,K:",m,g,D,K,
          "positive:",sum(c>0 for band in bands for c in band),
          "top signs:",[int(q>0)-int(q<0) for q in top],
          "placements weakest->strongest by k:",
          [[i*m for i in sorted(range(4),key=cs.__getitem__)] for cs in by_k],
          "all bands strictly increasing:",all(all(a<b for a,b in zip(B,B[1:])) for B in bands),
          flush=True)
    if all(c>0 for B in bands for c in B):
        ratio,p,k = max((Fraction(abs(top[p])*comb(m,k-K),c),p,k)
                        for p,B in enumerate(bands) for k,c in enumerate(B,K))
        print("largest absolute top contribution / c_k:",
              (p*m,k), "in [2^e,2^(e+1)), e =",
              (lambda x: x-(ratio < Fraction(2)**x))(
                  ratio.numerator.bit_length()-ratio.denominator.bit_length()) if ratio else "zero",
              flush=True)

start = perf_counter()
for m in (2,3):
    for g in (0,m,4*m):
        run_group(m,g)
print("elapsed small groups:",round(perf_counter()-start,2),flush=True)
for m in (4,6):
    Js,D,K,pairs = setup(m,4*m)
    start = perf_counter()
    probe = values(m,Js,pairs,K)
    print("largest-gap four-placement sample:",m,"K",K,"seconds",round(perf_counter()-start,4),
          "det bit lengths",[abs(x).bit_length() for x in probe],flush=True)
```
