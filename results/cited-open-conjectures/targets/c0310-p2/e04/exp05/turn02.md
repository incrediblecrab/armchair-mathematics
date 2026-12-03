```python
from fractions import Fraction as F
from itertools import combinations
from math import factorial, prod, lcm, gcd
from sympy import Matrix, Rational

def rat(x):
    return F(int(x.p), int(x.q))

def sums(a, b):
    return (sum((F(1,i) for i in range(a,b+1)), F(0)),
            sum((F(1,i*i) for i in range(a,b+1)), F(0)))

def second_order(J, N, X, Y):
    # For n >= N, replace H_N by X and H_N^(2) by Y.
    # Work with each column divided by j!, which preserves the ratio.
    r = len(J)
    info = {}
    for n in {i+j for i in range(r) for j in J}:
        h,q = sums(N+1 if n>=N else 1,n)
        if n>=N:
            h,q = X+h,Y+q
        u = (n+1)*h-n
        v = (u*u-((n+1)**2*q-2*(n+1)*h+n))/2
        info[n] = (u,v)
    A = Matrix([[prod(range(j+1,i+j+1)) for j in J] for i in range(r)])
    B,C = [Matrix([[A[i,l]*Rational(info[i+j][z]) for l,j in enumerate(J)]
                   for i in range(r)]) for z in range(2)]
    inv = A.inv()
    L = inv*B
    n2 = rat((inv*C).trace() + (L.trace()**2-(L*L).trace())/2)
    uv = [info[i+j] for i,j in enumerate(J)]
    d2 = sum(v for u,v in uv) + sum(u*w for (u,v),(w,z) in combinations(uv,2))
    edge = F(int(A.det()),prod(int(A[i,i]) for i in range(r)))
    return n2, d2, edge

expected = [(1935128087137,24),(1387813861347,25),(4871091293786,27),
            (1156634672618,28),(2236447328604,30),(3891370735264,32),
            (6418118360702,34),(1030396835490,35)]
for m in range(5,13):
    N = 2**m
    J = (0,1,2,3,N,N+1,N+2,N+3)
    vals = [second_order(J,N,F(x),F(y)) for x,y in [(0,0),(1,0),(-1,0),(0,1)]]
    polys = []
    for z in range(2):
        a,b,c,d = [v[z] for v in vals]
        polys.append((a,(b-c)/2,(b+c)/2-a,d-a))
    H,Q = sums(1,N)
    p,q = (a+b*H+c*H**2+d*Q for a,b,c,d in polys)
    R0 = vals[0][2]
    R2 = R0*p/q
    w,s = expected[m-5]
    assert R2*10**s//1 == w
    print("m",m,"floor(10^9 R2/R0)",10**9*p//q)
    if m == 12:
        print("R0",R0,"R2 numerator and denominator bits",R2.numerator.bit_length(),R2.denominator.bit_length())
        for label,poly in zip(("numerator / c0","denominator / d0"),polys):
            v = lcm(*(x.denominator for x in poly))
            print(label,": coefficients of (1,H,H^2,Q)",[int(x*v) for x in poly],"/",v)

r,N = 12,24
J = (*range(r-3),N,N+1,2*N)
n2,d2,edge = second_order(J,max(J)+r,F(0),F(0))
diag0 = prod(factorial(i+j) for i,j in enumerate(J))
c2 = diag0*edge*n2
den2 = diag0*d2
assert c2.denominator == den2.denominator == 1
print("three-tail minimum independently reconstructed: D",sum(range(r))+sum(J))
print("c2",c2,"diagonal coefficient",den2,"ratio",c2/den2)
```
