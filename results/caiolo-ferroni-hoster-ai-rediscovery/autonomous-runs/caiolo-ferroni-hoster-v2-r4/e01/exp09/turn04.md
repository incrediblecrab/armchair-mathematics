```python
from functools import cache
from math import comb, factorial, gcd
from time import monotonic

N = 88
B = [[comb(n,i) for i in range(n+1)] for n in range(N+1)]
fac = [factorial(n) for n in range(N+1)]

@cache
def R(n,l,m):
    if not 0 <= m <= n:
        return 0
    if n == 0:
        return 1
    return (l+m)*R(n-1,l,m) + R(n-1,l,m-1)

@cache
def mixed(P,Q,c):
    if P > Q:
        return mixed(Q,P,c)
    z = [0]*(c+P+1)
    for l in range(1 if c else 0,c+1):
        s = R(c,0,l)
        for m in range(P+1):
            z[l+m] += s*fac[m]*R(P,l,m)*R(Q,l,m)
    return tuple((k,v) for k,v in enumerate(z) if v)

# By Thm 4.9 and the maximal-chain descent interpretation, every
# coefficient is <= 2^(n-2) prod_{s=2}^n binom(s,2) < (N!)^2.
bits = (fac[N]**2).bit_length()
mask = (1 << bits)-1

@cache
def val(p,q,c):
    if p > q:
        return val(q,p,c)
    n = p+q+c
    if n == 1:
        return 1
    gaps = [0]*n
    for i,bi in enumerate(B[p]):
        for j,bj in enumerate(B[q]):
            scale = bi*bj
            t = n-i-j
            for k,v in mixed(p-i,q-j,c):
                if k < t:
                    gaps[t-k] += (scale*v)*val(i,j,k)
    # (F*)^{-1} H* = (zeta^rev)^sgn at x=2^bits; clear x-1.
    num = (-1)**(n-1)*(mask << (bits*(n-1)))
    for d,v in enumerate(gaps[1:],1):
        term = (v << ((d+1)*bits))-v
        num += term if d%2 else -term
    out,rem = divmod(num,mask)
    assert rem == 0 and out > 0
    return out

def H(a,b):
    v = val(a,b,0)
    h = []
    while v:
        h.append(v & mask)
        v >>= bits
    assert len(h) == a+b-1 and h == h[::-1] and min(h) > 0
    assert h[0] == sum((-1)**(a-k)*R(a,0,k)*fac[k-1]*k**b
                       for k in range(1,a+1))
    return h

def sign(f,k,j):
    # Horner at -k/2^j. Absolute rounding error is at most deg(f).
    z = f[-1]
    for c in reversed(f[:-1]):
        z = c-((k*z) >> j)
    if abs(z) <= len(f):
        z,e = f[-1],0
        for c in reversed(f[:-1]):
            e += j
            z = (c << e)-k*z
    return (z>0)-(z<0)

def sign_certificate(h):
    d = len(h)-1
    f = h
    if d%2:
        f = [h[0]]
        for c in h[1:-1]:
            f.append(c-f[-1])
        assert f[-1] == h[-1]
    J = max(1,max(v.bit_length()-u.bit_length()+2 for u,v in zip(h,h[1:])))
    for density in (1,4,16):
        prev = sign(f,1,0)
        changes = 0
        for j in range(J+2):
            e = (max(1,d*density//(1+j)**2)-1).bit_length()
            for k in range((2<<e)-1,(1<<e)-1,-1):
                s = sign(f,k,j+1+e)
                if s:
                    changes += bool(prev and prev != s)
                    prev = s
        changes += prev == -1
        if changes == d//2:
            return True
    return False

def sturm(h):
    import sympy as sp
    x = sp.Symbol("x")
    P = sp.Poly.from_list(h[::-1],x,domain=sp.ZZ).sqf_part()
    A = [int(z) for z in reversed(P.all_coeffs())]
    B1 = [i*A[i] for i in range(1,len(A))]
    def primitive(v):
        g = gcd(*v)
        return [s//g for s in v]
    signs = []
    while A:
        s = 1 if A[-1] > 0 else -1
        signs.append((s*(-1)**(len(A)-1),s))
        if not B1:
            break
        C = A[:]
        while len(C) >= len(B1):
            k = len(C)-len(B1)
            g = gcd(B1[-1],C[-1])
            u = abs(B1[-1])//g
            v = (C[-1]//g)*(1 if B1[-1]>0 else -1)
            C = [u*z for z in C]
            for i,z in enumerate(B1):
                C[k+i] -= v*z
            while C and C[-1] == 0:
                C.pop()
            if C:
                C = primitive(C)
        A,B1 = B1,[-z for z in C]
    return (P.degree(),) + tuple(sum(a[i]!=b[i] for a,b in zip(signs,signs[1:]))
                                 for i in (0,1))

def run():
    assert H(3,3) == [31,481,1075,481,31]
    start = monotonic()
    count = 0
    for n in range(14,N+1):
        for a in range(7,n//2+1):
            b = n-a
            h = H(a,b)
            if not sign_certificate(h):
                cert = sturm(h)
                print("direct Sturm", (a,b), cert, flush=True)
                if cert[1]-cert[2] < cert[0]:
                    print("WITNESS", (a,b), "H ascending", h, flush=True)
                    return
            count += 1
            if a == b and a%5 == 0:
                print("balanced", (a,b), "H(0)", h[0], "degree", len(h)-1, flush=True)
            if monotonic()-start > 235:
                print("time stop: full totals a+b through",n-1,
                      "also at total",n,"a=7 through",a,"count",count,flush=True)
                return
        if n%4 == 0:
            print("full totals a+b through",n,"count",count,
                  "seconds",round(monotonic()-start,1),flush=True)
    print("complete: 7 <= a <= b, a+b <=",N,"count",count,flush=True)

run()
```
