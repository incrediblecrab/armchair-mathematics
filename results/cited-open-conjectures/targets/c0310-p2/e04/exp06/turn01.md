```python
from math import comb, factorial, gcd, prod
from functools import reduce
from importlib.util import find_spec
from ctypes.util import find_library
from time import monotonic

print("Exact arithmetic backends:",
      {m: find_spec(m) is not None for m in ("flint", "gmpy2")},
      {m: find_library(m) for m in ("flint", "gmp")}, flush=True)

def det(A):
    A = [row[:] for row in A]
    r = len(A)
    prev, sign = 1, 1
    for i in range(r-1):
        if not A[i][i]:
            p = next((p for p in range(i+1, r) if A[p][i]), None)
            if p is None:
                return 0
            A[p], A[i] = A[i], A[p]
            sign = -sign
        pivot = A[i][i]
        for j in range(i+1, r):
            v = A[j][i]
            A[j][i+1:] = [(pivot*a-v*b)//prev
                           for a,b in zip(A[j][i+1:], A[i][i+1:])]
        prev = pivot
    return sign*A[-1][-1]

def interpolate(values):
    a, fact = [], 1
    while values:
        q, rem = divmod(values[0], fact)
        assert not rem
        a.append(q)
        fact *= len(a)
        values = [b-c for c,b in zip(values, values[1:])]
    p = [a[-1]]
    for i in range(len(a)-2, -1, -1):
        p = [a[i]-i*p[0]] + [x-i*y for x,y in zip(p,p[1:])] + [p[-1]]
    return p

def test(N):
    start = monotonic()
    J = [N+v+N*(v>=N//3)+3*N*(v>=2*N//3) for v in range(N)]
    ns = [v+j for v,j in enumerate(J)]
    D, d = sum(ns), sum(ns)//2
    indices = sorted({i+j for i in range(N) for j in J})
    edge = prod(factorial(j) for j in J)*prod(j-k for v,j in enumerate(J) for k in J[:v])
    L = [1]
    for n in ns:
        for h in range(1,n+1):
            b = n+1-h
            L = [b*L[0]]+[h*x+b*y for x,y in zip(L,L[1:])]+[h*L[-1]]
    assert L[0] == prod(factorial(n) for n in ns)
    vals = []
    for t in range(D+1):
        f = {n: prod(n+1+h*(t-1) for h in range(1,n+1)) for n in indices}
        cols = [[f[i+j] for i in range(N)] for j in J]
        scale = [reduce(gcd,col) for col in cols]
        vals.append(prod(scale)*det([[x//s for x in col] for col,s in zip(cols,scale)]))
    F = interpolate(vals)
    assert F[0] == edge and F == F[::-1] and sum(F) == vals[1]
    if N == 3:
        assert F[7] == 1334455250267352673378380639744
    H = [L[0]*c-edge*l for c,l in zip(F,L)]
    residual = H[:d+1]
    B, abs_sum = 0, 0
    worst_num, worst_den, worst_j = 1, 1, None
    neg_B, zero_B, neg_g = [], [], []
    for h in range(d+1):
        g = residual[h]
        n = D-2*h
        term = g*comb(n,d-h)
        B += term
        abs_sum += abs(term)
        if g < 0: neg_g.append(h)
        if B < 0: neg_B.append(h)
        if B == 0: zero_B.append(h)
        if abs_sum and (worst_j is None or B*worst_den < worst_num*abs_sum):
            worst_num,worst_den,worst_j = B,abs_sum,h
        w = 1
        for u in range(1,d-h+1):
            w = w*(n-u+1)//u
            residual[h+u] -= g*w
        if N == 3 and h in (1,d):
            print("N=3 exact: j, g_j, B_j =", h, g, B, flush=True)
    assert B == H[d]
    kmin = 1
    for k in range(2,d+1):
        if F[k]*L[kmin] < F[kmin]*L[k]:
            kmin = k
    print(dict(N=N,D=D,negative_prefixes=len(neg_B),first_negative=neg_B[:1],
               zero_prefixes=zero_B,negative_gamma_terms=len(neg_g),
               worst_prefix_j=worst_j,
               floor_1e9_B_over_partial_abs=10**9*worst_num//worst_den,
               interior_min_ratio_k=kmin,
               floor_1e9_Rmin_over_R0=10**9*F[kmin]*L[0]//(L[kmin]*edge),
               negative_H=[k for k in range(d+1) if H[k]<0][:5],
               nonpositive_F=sum(c<=0 for c in F),
               seconds=round(monotonic()-start,2)), flush=True)
    for k in range(d+1):
        if F[k] < 0:
            print("CANDIDATE", tuple(range(N)), tuple(J), k, D-k, F[k])
            break

for N in (3,6,9,12):
    test(N)
```
