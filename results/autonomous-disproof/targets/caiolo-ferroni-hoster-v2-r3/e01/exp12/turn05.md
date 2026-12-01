```python
from functools import cache
from hashlib import sha256
from math import comb, factorial
from time import monotonic
import sympy as sp

N = 64
s = (factorial(N)*factorial(N-1)).bit_length()
B = 1 << s
C = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]
fac = [factorial(i) for i in range(N+1)]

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
    for t in range(int(k>0),k+1):
        ways = A(k,0,t)
        for m in range(u+1):
            out[t+m] += ways*fac[m]*A(u,t,m)*A(v,t,m)
    return tuple((h,c) for h,c in enumerate(out) if c)

@cache
def H(i,j,k):
    n = i+j+k
    if n == 1:
        return 1
    sums = [0]*n
    for p,ip in enumerate(C[i]):
        for q,jq in enumerate(C[j]):
            u,v = (p,q) if p<=q else (q,p)
            for h,c in blocks(i-p,j-q,k):
                d = n-p-q-h
                if d:
                    sums[d] += ip*jq*c*H(u,v,h)
    z = (-1)**(n-1)*((B-1) << (s*(n-1)))
    for d,entry in enumerate(sums):
        if entry:
            w = (entry << (s*(d+1))) - entry
            z += w if d%2 else -w
    value,rem = divmod(z,B-1)
    assert not rem and value>0
    return value

def coefficients(a,b):
    # Coefficient bound: Thm 4.9 and the descent interpretation give
    # H(1) <= 2^(n-2) prod_{j=2}^n binom(j,2) < B.
    value = H(a,b,0)
    P = []
    while value:
        P.append(value & (B-1))
        value >>= s
    assert len(P)==a+b-1 and P==P[::-1] and min(P)>0
    assert P[0] == (-1)**(a+b-1)*sum(
        A(a,0,t)*(-1)**(t-1)*fac[t-1]*(-t)**b for t in range(1,a+1))
    return P

def sgn(z):
    return 1 if z>0 else -1 if z<0 else 0

def variations(signs):
    v = [k for k in signs if k]
    return sum(a!=b for a,b in zip(v,v[1:]))

def sturm(P):
    x = sp.Symbol("x")
    f = sp.Poly.from_list(P[::-1],x,domain=sp.ZZ)
    a = f.exquo(f.gcd(f.diff())).primitive()[1]
    ds = a.degree()
    b = a.diff().primitive()[1]
    seq = [a]
    while not b.is_zero:
        seq.append(b)
        r = a.prem(b)
        if b.LC()>0 or (a.degree()-b.degree()+1)%2==0:
            r = -r
        a,b = b,r.primitive()[1]
    return (ds,variations(sgn(g.LC())*(-1)**g.degree() for g in seq),
            variations(sgn(g.TC()) for g in seq))

def certificate(P):
    d = len(P)-1
    Q = P
    if d%2:
        Q = [P[0]]
        for c in P[1:-1]:
            Q.append(c-Q[-1])
        assert Q[-1]==P[-1]
    assert Q==Q[::-1]
    # Ordered dyadics from -1 to 0; evaluate exactly by homogeneous Horner.
    # Maximal sign changes imply squarefreeness and force the Sturm endpoint
    # variations of P to be (d,0), including the odd-degree root at -1.
    def ev(m,e):
        z = Q[-1]
        for j,c in enumerate(reversed(Q[:-1]),1):
            z = -m*z + (c << (e*j))
        return sgn(z)
    signs = [ev(1,0)]
    if signs[0]:
        for j in range(1,2*d+5):
            k = 3 if j<=24 else 0
            signs.extend(ev(m,j+k) for m in range((2<<k)-1,(1<<k)-1,-1))
        signs.append(sgn(Q[0]))
        if variations(signs)==d//2:
            return (d,d,0),"dyadic"
    return sturm(P),"Sturm"

start = monotonic()
digest = sha256()
tested = 0
fallback = 0
for n in range(4,N+1):
    for a in range(2,n//2+1):
        b = n-a
        P = coefficients(a,b)
        cert,method = certificate(P)
        ds,vi,vz = cert
        tested += 1
        fallback += method=="Sturm"
        # This encoding covers every coefficient of every polynomial.
        digest.update((f"{a},{b}:" + ",".join(map(str,P)) + "\n").encode("ascii"))
        if vi-vz < ds:
            print("WITNESS",(a,b),"ascending coefficients",P,"sqf,Vinf,V0",cert,flush=True)
            raise SystemExit
        if cert != (n-2,n-2,0):
            print("exception to simple-negative pattern",(a,b),cert,P,flush=True)
        if (a,b) in {(2,8),(3,7),(4,6),(5,5)}:
            print((a,b),"P ascending through center",P[:(len(P)+1)//2],
                  "sqf,Vinf,V0",cert,flush=True)
    if n%8==0 or monotonic()-start>210:
        print("complete through",n,"pairs",tested,"coefficient SHA256",digest.hexdigest(),
              "Sturm fallbacks",fallback,"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>210:
        break
```
