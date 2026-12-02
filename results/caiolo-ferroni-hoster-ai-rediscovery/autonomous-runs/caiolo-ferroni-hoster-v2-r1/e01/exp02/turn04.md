```python
from functools import cache
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R, Q = ring("q", sp.ZZ)
q = Q.as_expr()
zero, one = R.zero, R.one

@cache
def B(k, j):
    if not 0 <= j <= k:
        return zero
    if j == 0:
        return one
    return B(k-1, j-1) + Q**j * B(k-1, j)

@cache
def flags(k, mask):
    # Counts with prescribed intermediate ranks: rational P, T of rank k,
    # and coefficient of m inside C of rank k.
    if not mask:
        return one, one, zero
    j = mask.bit_length()
    p, t, s = flags(j, mask ^ (1 << (j-1)))
    return (B(k,j)*p,
            B(k-1,j)*p + B(k-1,j-1)*t,
            B(k-2,j-2)*s + Q**(2*j-2)*B(k-2,j-1)*t)

def flag_gamma(r):
    full = (1 << (r-1))-1
    h = [(p,s) for p,t,s in (flags(r,v) for v in range(full+1))]
    for i in range(r-1):
        bit = 1 << i
        for v in range(full+1):
            if v & bit:
                a,b = h[v]
                c,d = h[v ^ bit]
                h[v] = a-c,b-d
    A, S = [[zero]*((r+1)//2) for _ in range(2)]
    for v in range(1 << (r-2)):
        if not (v & (v << 1)):
            a,b = h[full ^ v]
            A[v.bit_count()] += a
            S[v.bit_count()] += b
    return A,S

for r in range(6,13):
    A,S = flag_gamma(r)
    n = comb(r,2)
    assert A[0] == Q**n and S[0] == Q**(n-1)
    for i in range(len(A)):
        a = comb(r-1-i,i)
        assert A[i].degree() == n-i and A[i].LC == a
        if i:
            assert S[i].degree() == n-i and S[i].LC == i*a
    print("r =",r,"; coefficients of lim A(q*t)/q^n:",
          [int(p.LC) for p in A],"; corresponding slope:",
          [0]+[int(p.LC) for p in S[1:]],flush=True)
    if r == 6:
        for label,g in (("intercept",A),("slope",S)):
            neg = -4*g[0]+2*Q*g[1]-Q**2*g[2]
            power = min(i for (i,) in neg)
            reduced = sp.cancel(neg.as_expr()/q**power)
            shifted = sp.Poly(reduced.subs(q,q+2),q)
            print(label,": -4 G_part(-q/2) / q^",power,
                  "in ascending powers of q-2 =",shifted.all_coeffs()[::-1])
        a,b,c = [p.as_expr().subs(q,2) for p in A]
        u,v,w = [p.as_expr().subs(q,2) for p in S]
        print("q=2 discriminant, ascending m:",
              [b*b-4*a*c,2*b*v-4*(a*w+c*u),v*v-4*u*w])
```
