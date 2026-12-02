```python
from functools import cache
from itertools import accumulate
from math import comb, factorial
from time import monotonic
import sympy as sp

x = sp.Symbol("x")

@cache
def A(n, t, m):
    if m < 0 or m > n:
        return 0
    if n == 0:
        return 1
    return (t+m)*A(n-1, t, m) + A(n-1, t, m-1)

@cache
def blocks(u, v, k):
    if u > v:
        return blocks(v, u, k)
    out = [0]*(k+u+1)
    for t in range(k+1):
        s = A(k, 0, t)
        if s:
            for m in range(u+1):
                out[t+m] += s*factorial(m)*A(u,t,m)*A(v,t,m)
    return tuple((h,c) for h,c in enumerate(out) if c)

@cache
def H(i,j,k):
    if i > j:
        return H(j,i,k)
    n = i+j+k
    if n == 1:
        return (1,)
    diff = [0]*(n+1)
    diff[n-1] = (-1)**(n-1)
    diff[n] = -diff[n-1]
    for p in range(i+1):
        for q in range(j+1):
            choose = comb(i,p)*comb(j,q)
            for h,c in blocks(i-p,j-q,k):
                d = n-p-q-h
                if d == 0:
                    assert (p,q,h,c) == (i,j,k,1)
                    continue
                weight = choose*c*(1 if d%2 else -1)
                for e,v in enumerate(H(p,q,h)):
                    z = weight*v
                    diff[e] += z
                    diff[e+d+1] -= z
    out = tuple(accumulate(diff))
    assert out[-2:] == (0,0)
    P = out[:-2]
    assert P == P[::-1] and min(P) > 0
    return P

def variations(signs):
    s = [v for v in signs if v]
    return sum(a != b for a,b in zip(s,s[1:]))

def sgn(v):
    return 1 if v > 0 else -1 if v < 0 else 0

def sturm_chain(f):
    a = f.primitive()[1]
    b = a.diff().primitive()[1]
    out = [a]
    while not b.is_zero:
        out.append(b)
        r = a.prem(b)
        if b.LC() > 0 or (a.degree()-b.degree()+1)%2 == 0:
            r = -r
        a,b = b,r.primitive()[1]
    return out

def certificate(P):
    f = sp.Poly.from_list(P[::-1],x,domain=sp.ZZ)
    seq = sturm_chain(f)
    if seq[-1].degree() > 0:
        seq = sturm_chain(f.exquo(seq[-1]))
    return (seq[0].degree(),
            variations([sgn(g.LC())*(-1)**g.degree() for g in seq]),
            variations([sgn(g.TC()) for g in seq]))

def check(a,b):
    P = H(a,b,0)
    signed_mu = (-1)**(a+b-1)*sum(
        A(a,0,t)*(-1)**(t-1)*factorial(t-1)*(-t)**b for t in range(1,a+1))
    assert P[0] == signed_mu
    return P,certificate(P)

# Exhaust all intermediate balances, including odd degrees.
# H(a,b,0) above gives every polynomial exactly in ascending order.
# Group a row only when all its certificates agree.
start = monotonic()
tested = 0
for n in range(4,41):
    groups = {}
    for a in range(2,n//2+1):
        b = n-a
        P,cert = check(a,b)
        tested += 1
        groups.setdefault(cert,[]).append(a)
        if n == 7 or (n == 9 and a in (2,4)) or (n == 15 and a in (2,7)):
            print("K", (a,b), "ascending through center", P[:(len(P)+1)//2],
                  "sqf degree,V(-inf),V(0)", cert, flush=True)
        if cert[1]-cert[2] < cert[0]:
            print("WITNESS K", (a,b), "full ascending P", P, "certificate", cert, flush=True)
            raise SystemExit
    summary = [(aa[0],aa[-1],len(aa),c) for c,aa in groups.items()]
    print("a+b",n,"(first a,last a,count,(sqf degree,V(-inf),V(0)))",summary,flush=True)
    if monotonic()-start > 210:
        break
print("complete rows through", n, "pairs", tested, "seconds", round(monotonic()-start,2))
```
