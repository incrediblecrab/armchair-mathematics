```python
from functools import cache
from math import comb, factorial
from time import monotonic
import sympy as sp

@cache
def A(n,t,m):
    if not 0 <= m <= n:
        return 0
    if n == 0:
        return 1
    return (t+m)*A(n-1,t,m) + A(n-1,t,m-1)

@cache
def blocks(u,v,k):
    if u > v:
        return blocks(v,u,k)
    out = [0]*(k+u+1)
    for t in range(k+1):
        for m in range(u+1):
            out[t+m] += A(k,0,t)*factorial(m)*A(u,t,m)*A(v,t,m)
    return [(h,c) for h,c in enumerate(out) if c]

def solver(N):
    # Evaluate at a power of two larger than every coefficient. By Thm 4.9
    # each maximal chain contributes at most 2^(n-2) at x=1; there are at
    # most prod_{j=2}^n binom(j,2) chains, since each step merges two blocks.
    s = (factorial(N)*factorial(N-1)).bit_length()
    B = 1 << s

    @cache
    def H(i,j,k):
        n = i+j+k
        if n == 1:
            return 1
        by_gap = [0]*n
        for p in range(i+1):
            for q in range(j+1):
                choose = comb(i,p)*comb(j,q)
                for h,c in blocks(i-p,j-q,k):
                    d = n-p-q-h
                    if d:
                        by_gap[d] += choose*c*H(min(p,q),max(p,q),h)
        z = (-1)**(n-1) * ((B-1) << (s*(n-1)))
        for d,u in enumerate(by_gap):
            if u:
                v = (u << (s*(d+1))) - u
                z += v if d%2 else -v
        ans,rem = divmod(z,B-1)
        assert not rem and ans > 0
        return ans

    def polynomial(a,b):
        z = H(a,b,0)
        P = []
        while z:
            P.append(z & (B-1))
            z >>= s
        assert len(P) == a+b-1 and P == P[::-1] and min(P) > 0
        assert P[0] == (-1)**(a+b-1)*sum(
            A(a,0,t)*(-1)**(t-1)*factorial(t-1)*(-t)**b for t in range(1,a+1))
        return P
    return polynomial

def sign(z):
    return 1 if z > 0 else -1 if z < 0 else 0

def certificate(P):
    d = len(P)-1
    Q = P
    if d%2:
        Q = [P[0]]
        for c in P[1:-1]:
            Q.append(c-Q[-1])
        assert Q[-1] == P[-1]
    descending = Q[::-1]

    @cache
    def ev(m,e):
        z = descending[0]
        for j,c in enumerate(descending[1:],1):
            z = -m*z + (c << (e*j))
        return sign(z)

    # Distinct sign changes on (-1,0) give distinct reciprocal roots on
    # (-infinity,-1). If they exhaust the degree, Sturm's endpoint
    # variations are forced to be exactly (d,0), since neither exceeds d.
    if ev(1,0):
        for k in range(7):
            last,changes = ev(1,0),0
            for j in range(1,2*d+5):
                ell = k if j <= 24 or k == 6 else 0
                M = 1 << ell
                for m in range(2*M-1,M-1,-1):
                    v = ev(m,j+ell)
                    if v:
                        changes += v != last
                        last = v
            changes += last != sign(Q[0])
            if changes == d//2:
                return d,d,0,("dyadic mesh",k,"sign changes",changes)

    # An inconclusive mesh is not a failure certificate.
    x = sp.Symbol("x")
    f = sp.Poly.from_list(P[::-1],x,domain=sp.ZZ)
    a = f.exquo(f.gcd(f.diff())).primitive()[1]
    ds = a.degree()
    b = a.diff().primitive()[1]
    seq = [a]
    while not b.is_zero:
        seq.append(b)
        r = a.prem(b)
        if b.LC() > 0 or (a.degree()-b.degree()+1)%2 == 0:
            r = -r
        a,b = b,r.primitive()[1]
    def var(s):
        s = [u for u in s if u]
        return sum(u != v for u,v in zip(s,s[1:]))
    return ds,var([sign(g.LC())*(-1)**g.degree() for g in seq]),var(
        [sign(g.TC()) for g in seq]),"primitive Sturm chain"

start = monotonic()
for N,pairs in [
    (64,[(2,62),(8,56),(16,48),(31,32),(32,32)]),
    (128,[(2,125),(2,126),(3,125),(4,124),(8,120)])]:
    poly = solver(N)
    for a,b in pairs:
        P = poly(a,b)
        ds,vi,vz,method = certificate(P)
        print((a,b),"degree,sqf,V(-inf),V(0)",(len(P)-1,ds,vi,vz),
              method,"c0,c1,center",(P[0],P[1],P[(len(P)-1)//2]),
              "seconds",round(monotonic()-start,2),flush=True)
        if vi-vz < ds:
            print("WITNESS: ascending polynomial coefficients",P,flush=True)
            raise SystemExit
        if monotonic()-start > 200:
            raise SystemExit
```
