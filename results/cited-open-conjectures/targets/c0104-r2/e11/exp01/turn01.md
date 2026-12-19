```python
from math import comb, factorial
from time import monotonic
from importlib.util import find_spec
from ctypes.util import find_library
import numpy as np

print("arithmetic backends:", {m: find_spec(m) is not None for m in
      ("flint", "gmpy2", "numba")}, "libraries:",
      {m: find_library(m) for m in ("flint", "gmp", "gmpxx")}, flush=True)

def entry(n, y):
    # Set a+b=1, ab=y. Pair the factors indexed by h and n-h in (8.1).
    c, d, e = 1, 0, 0
    for h in range(1, (n+1)//2):
        f = h*(n-h) + (n-2*h)**2*y
        c, d, e = f*c, f*d+n*c, f*e+n*d+c
    if n % 2 == 0:
        f = n//2
        c, d, e = f*c, f*d+c, f*e+d
    return c, d, e

def adjdet(A):
    n = len(A)
    W = [list(row) + [int(i == j) for j in range(n)]
         for i, row in enumerate(A)]
    last, sign = 1, 1
    for k in range(n):
        if not W[k][k]:
            h = next((h for h in range(k+1, n) if W[h][k]), None)
            if h is None:
                raise ArithmeticError("singular evaluation node")
            W[k], W[h] = W[h], W[k]
            sign = -sign
        row, piv = W[k], W[k][k]
        for i in range(n):
            if i != k:
                f = W[i][k]
                W[i] = [(piv*v-f*u)//last for v, u in zip(W[i], row)]
        last = piv
    return sign*last, sign*np.array([row[n:] for row in W], dtype=object)

def at_node(r, s, L, M, y):
    seq = [None] + [entry(n, y) for n in range(1, s+L[-1]+M[-1]+1)]
    A, B, C = (np.array([[seq[s+i+j][h] for j in M] for i in L],
                        dtype=object) for h in range(3))
    d0, S = adjdet(A)
    SB = S @ B
    d1 = SB.trace()
    num = d1*S - SB @ S
    assert not np.any(num % d0)
    S1 = num // d0
    w = (S1*B.T).sum()
    assert w % 2 == 0
    d2 = (S*C.T).sum() + w//2
    out = []
    for p in range(1, s):
        q = s-p
        u, u1 = (np.array([seq[p+i][h] for i in L], dtype=object)
                 for h in range(2))
        v, v1 = (np.array([seq[q+j][h] for j in M], dtype=object)
                 for h in range(2))
        Su = S @ u
        out.append((d0, d1-v@Su, d2-v1@Su-v@(S1@u+S@u1)))
    return out

def interpolate(vals):
    # Integer monomial coefficients from values at 0,1,...; last node is spare.
    spare = vals[-1]
    row = vals[:-1]
    newton = []
    f = 1
    for k in range(len(row)):
        if k:
            f *= k
        c, rem = divmod(row[0], f)
        assert not rem
        newton.append(c)
        row = [v-u for u, v in zip(row, row[1:])]
    a = [newton[-1]]
    for k in range(len(newton)-2, -1, -1):
        a = [newton[k]-k*a[0]] + [u-k*v for u,v in zip(a,a[1:])] + [a[-1]]
    value = 0
    for c in reversed(a):
        value = value*(len(vals)-1)+c
    assert value == spare
    return a

def scan(r, s):
    L = [k+r*(3*k >= r-1) for k in range(r-1)]
    M = [k+2*r*(3*k >= 2*(r-1)) for k in range(r-1)]
    D = (r-1)*s+sum(L)+sum(M)
    m0 = D-r+1
    rows = [at_node(r, s, L, M, y) for y in range(m0//2+2)]
    counts = []
    for h in range(3):
        t, m = r-1+h, m0-h
        n = m//2
        # y^j rehomogenizes to (ab)^j (a+b)^(m-2j).
        weights = [[comb(m-2*j, v-j) for j in range(v+1)] for v in range(n+1)]
        pos = zero = neg = 0
        for p in range(1, s):
            f = interpolate([row[p-1][h] for row in rows[:n+2]])
            for v, b in enumerate(weights):
                c = sum(i*j for i,j in zip(f,b))
                mult = 1 if 2*v == m else 2
                if c < 0:
                    I = [0]+[p+i for i in L]
                    J = [0]+[s-p+j for j in M]
                    print("CANDIDATE", I, J, "(t,u,v,c)", (t,m-v,v,c), flush=True)
                    raise SystemExit
                pos += mult*(c > 0)
                zero += mult*(c == 0)
                if (r,s,p,h,v) == (8,2,1,2,9):
                    print("sample I,J =", [0]+[p+i for i in L],
                          [0]+[s-p+j for j in M], "(t,u,v,c) =", (t,m-v,v,c))
        assert pos+zero == (s-1)*(m+1)
        counts.append((pos,zero,neg))
    return D, counts

for r in (8,12):
    for s in (2,r,2*r):
        start = monotonic()
        D, counts = scan(r,s)
        print("r,s,D =", (r,s,D), "counts (+,0,-) by ascending x-degree =", counts,
              "seconds =", round(monotonic()-start,2), flush=True)
```
