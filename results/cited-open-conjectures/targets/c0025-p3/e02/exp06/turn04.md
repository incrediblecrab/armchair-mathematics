```python
from fractions import Fraction as F
from collections import Counter
from itertools import accumulate
from math import factorial, prod

N = 23
dims = (5, 7, 11, 13, 17, 19, 23)

def partitions(n, cap):
    if n == 0:
        yield ()
    for j in range(min(n, cap), 0, -1):
        for rest in partitions(n-j, j):
            yield (j,) + rest

types = [[] for _ in range(N+1)]
for n in range(N+1):
    for p in partitions(n, n):
        if 1 not in p:
            m = tuple(Counter(p).values())
            e = sum((2*i+1)*v for i,v in enumerate(p)) - sum(v*(v+1)//2 for v in m)
            types[n].append((e,m))

def exp_log(weights):
    # exp(sum_{k>=1} weights[k]*u^k/k)
    a = [F(1)]
    for n in range(1, N+1):
        a.append(sum(weights[k]*a[n-k] for k in range(1,n+1))/n)
    return a

def mul(a,b):
    return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(N+1)]

def power(a,s):
    p = [F(1)]
    for n in range(1,N+1):
        p.append(sum(((s+1)*j-n)*a[j]*p[n-j] for j in range(1,n+1))/n)
    return p

sym = list(accumulate(F((-1)**i,factorial(i)) for i in range(N+1)))
grid = []
for f in range(1,13):
    q = 2**f
    s = q+1
    v = [0]+[F(1,q**k-(-1)**k) for k in range(1,N+1)]
    t = [1]+list(accumulate((q**k-(-1)**k for k in range(1,N+1)), int.__mul__))
    A = exp_log(v)
    assert all(A[n] == F(q**(n*(n-1)//2),t[n]) for n in range(N+1))
    B = [sum((F(1,q**e*prod(t[j] for j in m)) for e,m in row),F(0)) for row in types]

    # T = A exp(-u/s); H = 1/((1-u)A^s). Both have nonnegative log coefficients.
    T = exp_log([0,0]+v[2:])
    H = exp_log([0]+[1-s*v[k] for k in range(1,N+1)])
    assert all(x>=0 for x in T+H)
    for n in range(2,N+1):
        regular = F(1,s*q**(n-1))
        r = A[n-1]/(s*A[n])
        rprev = A[n-2]/(s*A[n-1])
        assert A[n]-T[n] >= A[n]*r*(1-rprev/2) >= A[n]*F(q-1,2*q)
        assert B[n] >= regular >= A[n]*(1-F(1,q*q)) >= T[n]
        if n>=3:
            assert regular > T[n]

    delta = mul(H,power(B,s))
    assert mul(H,power(T,s)) == sym
    for d in dims:
        if s%d:
            assert delta[d] > sym[d] >= F(11,30) > F(89,325)
            grid.append((delta[d],d,q))
    if q==2:
        assert delta[5] == F(5593,12672)
        d=7
        order=q**(d*(d-1)//2)*prod(q**i-(-1)**i for i in range(2,d+1))
        print("PSU_7(2): degree, D, |G|, delta:",
              q**(d-1)*(q**d+1)//s, delta[d]*order, order, delta[d])
print("grid size; minimum (delta,d,q):",len(grid),min(grid))
print("sharp comparison constants for d=3,5; margins over target:",
      sym[3],sym[5],sym[3]-F(89,325),sym[5]-F(89,325))
```
