```python
import ctypes.util
import importlib.util
import shutil
import tempfile
from pathlib import Path

print("libraries:", {s: bool(importlib.util.find_spec(s)) for s in ("flint", "gmpy2")})
print("native:", {s: ctypes.util.find_library(s) for s in ("flint", "gmp")}, "C++:", shutil.which("c++"))

source = r'''
from math import comb, factorial, prod
from fractions import Fraction
from time import monotonic
try:
    import gmpy2
    Z, divexact = gmpy2.mpz, gmpy2.divexact
except ImportError:
    Z = int
    def divexact(x, y): return x // y

def det(A):
    r = len(A)
    prev, sign = 1, 1
    for p in range(r-1):
        if not A[p][p]:
            q = next((q for q in range(p+1,r) if A[q][p]), None)
            if q is None: return 0
            A[p], A[q] = A[q], A[p]
            sign = -sign
        top = A[p]
        pivot = top[p]
        for row in A[p+1:]:
            m = row[p]
            for j in range(p+1,r):
                row[j] = divexact(pivot*row[j] - m*top[j], prev)
        prev = pivot
    return sign*A[-1][-1]

def columns(kind, r, param, L):
    if kind == "two":
        return list(range(r, 2*r-2)) + [2*r-2+L, 2*r-1+L]
    return sorted(param+j+(L if 4 <= j <= 7 else 0) for j in range(12))

def scan(kind,r,param,L):
    start = monotonic()
    J = columns(kind,r,param,L)
    D = sum(J) + r*(r-1)//2
    d, odd = divmod(D,2)
    assert not odd
    indices = sorted({i+j for j in J for i in range(r)})
    scale = prod(Z(factorial(j)) for j in J)
    ratios = [[Z(factorial(i+j)//factorial(j)) for j in J] for i in range(r)]
    edge = scale*prod(j-h for k,j in enumerate(J) for h in J[:k])

    # H(v)=M(v,v+1)=Q(v(v+1)); symmetry and even homogeneity give Q in Z[X].
    samples = []
    for v in range(d+1):
        b = {n: Z(comb((n+1)*(v+1)-1,n)) for n in indices}
        A = [[b[i+j]*w for j,w in zip(J,row)] for i,row in enumerate(ratios)]
        samples.append(scale*det(A))
    assert samples[0] == edge
    newton = [samples[0]]
    for h in range(1,d+1):
        samples = [divexact(y-x,h*(2*i+h+1)) for i,(x,y) in enumerate(zip(samples,samples[1:]))]
        newton.append(samples[0])

    q = [newton[-1]]
    for i in reversed(range(d)):
        x = i*(i+1)
        q = [newton[i]-x*q[0]] + [a-x*b for a,b in zip(q,q[1:])] + [q[-1]]
    # M(t,1)=(1-t)^D Q(t/(1-t)^2). Only half its coefficients are independent.
    c = []
    for k in range(d+1):
        w = 1
        z = q[k]
        for j in reversed(range(k)):
            n, m = D-2*j, k-j
            w = -divexact(w*n*(n-1),m*(n-m))
            z += q[j]*w
        c.append(z)
    assert c[0] == edge
    at_one = det([[Z(i+j+1)**(i+j) for j in J] for i in range(r)])
    assert 2*sum(c[:-1])+c[-1] == at_one
    bad = next(((k,int(x)) for k,x in enumerate(c) if x < 0),None)
    print(kind,r,param,L,"D",D,"positive half",sum(x>0 for x in c),"/",d+1,
          "rises",sum(y>x for x,y in zip(c,c[1:])),"/",d,
          "floor(c1/c0)",int(c[1]//edge),"center mod 1000000007",int(c[-1]%1000000007),
          "seconds",round(monotonic()-start,2),flush=True)
    if bad:
        import sys
        sys.set_int_max_str_digits(0)
        print("NEGATIVE",J,bad,flush=True)
    return bad
'''
work = Path(tempfile.mkdtemp(prefix="sgs_adjacent_"))
(work/"scan.py").write_text(source)
print("saved:",work/"scan.py",flush=True)
exec(source)
for L in (16,32,64,128):
    if scan("four",12,0,L):
        break
```
