```python
from ctypes.util import find_library
from importlib.util import find_spec
from shutil import which
from time import monotonic
from fractions import Fraction
from math import isqrt
from sympy import Matrix

print("native LLL options:", {s: find_library(s) for s in ("fplll","flint","pari","ntl","gmp")},
      "compilers:", {s: which(s) for s in ("g++","gcc")},
      "numba:", bool(find_spec("numba")), flush=True)

def folded(m, N, p):
    def mul(a,b):
        out = [0]*m
        for j,x in enumerate(a):
            if x:
                for k,y in enumerate(b):
                    out[(j+k)%m] += x*y
        return [v%p for v in out]
    a = [1]+[0]*(m-1)
    b = [1,-1]+[0]*(m-2)
    while N:
        if N & 1:
            a = mul(a,b)
        N //= 2
        if N:
            b = mul(b,b)
    return a

def components(m,N,p):
    a = folded(m,N,p)
    R = lambda j: (N+3-j)%m
    reps = [j for j in range(m) if j<=R(j)]
    for sign in (1,-1):
        js = reps[1:] if sign==1 else [j for j in reps if j!=R(j)]
        # Symmetric component: subtract its value at the first orbit
        # (constant words are in the kernel). Antisymmetric fixed points are zero.
        yield sign, [[(a[(j-i)%m] + (sign*a[(R(j)-i)%m] if j!=R(j) else 0))%p
                       for j in js] for i in (0,1)]

def kernel_basis(C,p):
    a,b = C
    d = len(a)
    for s in range(d):
        for t in range(s+1,d):
            det = (a[s]*b[t]-a[t]*b[s])%p
            if det:
                break
        else:
            continue
        break
    else:
        raise ValueError("rank below two")
    inv = pow(det,-1,p)
    ids = [s,t]+[j for j in range(d) if j not in (s,t)]
    B = [[0]*d for _ in range(d)]
    B[0][0] = B[1][1] = p
    for i,j in enumerate(ids[2:],2):
        B[i][0] = ((a[t]*b[j]-b[t]*a[j])*inv)%p
        B[i][1] = ((b[s]*a[j]-a[s]*b[j])*inv)%p
        B[i][i] = 1
    return Matrix(B), [[row[j] for j in ids] for row in C]

def min_gs_sq(B):
    G = (B*B.T).tolist()
    G = [[int(v) for v in row] for row in G]
    last = 1
    vals = []
    for k in range(len(G)):
        pivot = G[k][k]
        vals.append(Fraction(pivot,last))
        for i in range(k+1,len(G)):
            for j in range(i,len(G)):
                G[i][j] = G[j][i] = (pivot*G[i][j]-G[i][k]*G[k][j])//last
        last = pivot
    return min(vals),last

m,N,p = 79,8190,2**127-1
for sign,C in components(m,N,p):
    start = monotonic()
    B,C = kernel_basis(C,p)
    B = B.lll(delta=Fraction(3,4))
    assert all(int(x)%p==0 for x in B*Matrix(C).T)
    lower,det_sq = min_gs_sq(B)
    assert det_sq==p**4
    d = B.rows
    # If N+e is a hit, (1-S)^e b is in the N-kernel.
    # Its oscillation is <=2^e (including e=0). Paired sums after
    # anchoring have magnitude <=2^(e+1); paired differences <=2^e.
    factor = 4 if sign==1 else 1
    e = -1
    while d*factor*4**(e+1)<lower:
        e += 1
    print("m,N,component,rank,floor(min GS length),certified max shift,seconds:",
          m,N,sign,d,isqrt(lower.numerator//lower.denominator),e,
          round(monotonic()-start,2),flush=True)
```
