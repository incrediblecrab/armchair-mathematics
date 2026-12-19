```python
from math import prod, factorial, gcd, comb
from time import monotonic
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which

print("arithmetic backends:", {s: bool(find_spec(s)) for s in ("flint", "gmpy2")},
      {s: find_library(s) for s in ("flint", "gmp", "gmpxx")},
      "C++:", which("c++"), flush=True)

def det(A):
    A = [row[:] for row in A]
    r = len(A)
    sign, prev = 1, 1
    for i in range(r-1):
        p = next((p for p in range(i, r) if A[p][i]), None)
        if p is None:
            return 0
        if p != i:
            A[p], A[i] = A[i], A[p]
            sign = -sign
        pivot = A[i][i]
        for j in range(i+1, r):
            x = A[j][i]
            for k in range(i+1, r):
                A[j][k] = (pivot*A[j][k] - x*A[i][k]) // prev
        prev = pivot
    return sign*A[-1][-1]

def interpolate_at_integers(values):
    diffs = list(values)
    newton = []
    fac = 1
    for h in range(len(values)):
        if h:
            fac *= h
        q, rem = divmod(diffs[0], fac)
        assert rem == 0
        newton.append(q)
        diffs = [b-a for a,b in zip(diffs, diffs[1:])]
    p = [newton[-1]]
    for j in range(len(newton)-2, -1, -1):
        p = [newton[j]-j*p[0]] + [a-j*b for a,b in zip(p,p[1:])] + [p[-1]]
    return p

def run(N):
    start = monotonic()
    J = [N+v+N*(v>=N//3)+3*N*(v>=2*N//3) for v in range(N)]
    D = N*(N-1)//2+sum(J)
    ns = {i+j for i in range(N) for j in J}
    def eval_det(t):
        f = {n: prod(n+1+h*(t-1) for h in range(1,n+1)) for n in ns}
        return det([[f[i+j] for j in J] for i in range(N)])
    c = interpolate_at_integers([eval_det(t) for t in range(D+1)])
    edge = prod(factorial(j) for j in J)*prod(b-a for v,b in enumerate(J) for a in J[:v])
    assert c == c[::-1] and c[0] == edge
    v = 3
    g = {n: factorial(n)*comb((n+1)*v-1,n) for n in ns}
    assert sum(x*(v-1)**k*v**(D-k) for k,x in enumerate(c)) == det(
        [[g[i+j] for j in J] for i in range(N)])
    scan = [*range(2,D//4), *range(D//4+1,D//2+1), D//4, 1, 0]
    bad = next((k for k in scan if c[k]<0), None)
    if bad is not None:
        print("HIT", list(range(N)), J, D, bad, c[bad], flush=True)
        return False
    print("N,D,shoulder,above-quarter,positive,total,strict-rise-to-middle,seconds:",
          N,D,len(range(2,D//4)),len(range(D//4+1,D//2+1)),
          sum(x>0 for x in c),len(c),all(c[k-1]<c[k] for k in range(1,D//2+1)),
          round(monotonic()-start,2),flush=True)
    if N == 3:
        print("N=3: k=0,2,6,7,15:", [(k,c[k]) for k in (0,2,6,7,15)],flush=True)
    return True

for N in (3,6,9,12):
    if not run(N):
        break
```
