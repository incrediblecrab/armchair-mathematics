```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from collections import Counter
import json
import shutil
import numpy as np
from sympy import factorint, primerange

N = 57
print("Optional arithmetic tools:", {s: shutil.which(s) for s in ("sage", "gp", "mwrank", "Magma")})
primes = list(primerange(3, 104))
H = [i for i in range(N) if isqrt(1 + 24*i)**2 == 1 + 24*i]
print("Exact benchmark:", len(H), H, flush=True)

# For offsets (0,b,c,d), normalize the first square to 1. A solution of
# 1+i*t=square maps to E: y^2=x(x+A)(x+B), x=bc+bcd*t.
# The constant solution maps to P=(bc,bcd). Only try rank zero when P
# can be torsion: Mazur and full rational E[2] imply ord(2P) in {1,2,3,4}.
@lru_cache(None)
def prime_factors(k):
    return tuple(int(p) for p in factorint(abs(k)))

@lru_cache(None)
def local_data(p, m):
    z = np.arange(m, dtype=np.int64)
    sq = np.zeros(m, dtype=bool)
    z2 = z*z % m
    sq[z2] = True
    v2 = z2[::p]
    return z2*z2 % m, z2, v2*v2 % m, v2, sq

def locally_possible(D, a, b, p, m):
    # Primitive (u,v) modulo p: scale v to 1, or scale u to 1 with p|v.
    u4,u2,v4,v2,sq = local_data(p,m)
    e,f,g = D % m, a % m, (b//D) % m
    return (sq[(e*u4+f*u2+g) % m].any() or
            sq[(e+f*v2+g*v4) % m].any())

@lru_cache(None)
def image_bound(a,b):
    # Standard rational 2-isogeny descent: possible x-squareclasses D
    # satisfy w^2=D*u^4+a*u^2*v^2+(b/D)*v^4 for coprime u,v.
    ds = [1]
    for p in prime_factors(b):
        ds += [p*v for v in ds]
    ps = sorted(set(prime_factors(b) + prime_factors(a*a-4*b)) - {2})
    mods = [(2,256)] + [(p,p*p) for p in ps]
    ans = []
    for k in ds:
        for D in (k,-k):
            if D < 0 and b > 0 and (a <= 0 or a*a < 4*b):
                continue
            if all(locally_possible(D,a,b,p,m) for p,m in mods):
                ans.append(D)
    return tuple(ans)

def rank0_certificate(A,B):
    for root in (0,-A,-B):
        r,s = [root-v for v in (0,-A,-B) if v != root]
        a,b = r+s,r*s
        I = image_bound(a,b)
        if len(I) > 4:
            continue
        J = image_bound(-2*a,a*a-4*b)
        if len(I)*len(J) <= 4:
            return [root,list(I),list(J)]
    return None

def add(P,Q,A,B):
    if P is None: return Q
    if Q is None: return P
    x,y = P
    u,v = Q
    if x == u and y == -v: return None
    k = ((3*x*x+2*(A+B)*x+A*B)/(2*y) if x == u else (v-y)/(u-x))
    z = k*k-A-B-x-u
    return z,k*(x-z)-y

def sqrat(z):
    return z >= 0 and isqrt(z.numerator)**2 == z.numerator and isqrt(z.denominator)**2 == z.denominator

def reduction_bound(A,B,order):
    bound = 0
    used = []
    for p in primes:
        if A*B*(A-B) % p == 0: continue
        squares = {i*i % p for i in range(1,p)}
        cnt = 1
        for x in range(p):
            f = x*(x+A)*(x+B) % p
            cnt += 1 if f == 0 else 2 if f in squares else 0
        bound = gcd(bound,cnt)
        used.append([int(p),cnt])
        if bound == order: break
    return bound,used

four = {}
certs = []
stats = Counter()
for d in range(3,N):
    for b,c in combinations(range(1,d),2):
        if gcd(gcd(b,c),d) != 1: continue
        A,B = b*(d-c),c*(d-b)
        u = (d-b-c)**2                   # x(2P)=u/4
        if u:
            num = (u*u-16*A*B)**2
            den = 16*u*(u+4*A)*(u+4*B)
            if num and 4*num != u*den: continue
        stats["torsion candidates"] += 1
        cert = rank0_certificate(A,B)
        if cert is None: continue
        stats["rank zero"] += 1
        G = {None, (F(0),F(0)), (F(-A),F(0)), (F(-B),F(0))}
        T = (F(b*c),F(b*c*d))
        P = T
        while P not in G:
            G |= {add(P,Q,A,B) for Q in tuple(G)}
            P = add(P,T,A,B)
            assert len(G) <= 16
        order,used = reduction_bound(A,B,len(G))
        if order != len(G):
            stats["unresolved torsion bound"] += 1
            continue
        ts = set()
        for P in G:
            if P is None: continue
            t = (P[0]-b*c)/(b*c*d)
            if t > 0 and all(sqrat(1+i*t) for i in (b,c,d)):
                ts.add(t)
        four[(b,c,d)] = tuple(sorted(ts))
        certs.append([[b,c,d],cert,len(G),used,[[t.numerator,t.denominator] for t in sorted(ts)]])
        stats["certified quartets"] += 1
        stats["with positive slopes"] += bool(ts)

def classified_five(S):
    for T in combinations(S,4):
        h = T[0]
        g = gcd(gcd(T[1]-h,T[2]-h),T[3]-h)
        key = tuple((v-h)//g for v in T[1:])
        if key not in four: continue
        out = set()
        for v in four[key]:
            v /= g
            # At h the term is normalized to 1; renormalize at index 0.
            if 1-h*v <= 0: continue
            t = v/(1-h*v)
            if all(sqrat(1+i*t) for i in S):
                out.add(t)
        return tuple(sorted(out))
    return None

five = []
by_span = Counter()
for s in combinations(range(1,19),4):
    S = (0,)+s
    ts = classified_five(S)
    by_span[(s[-1],"all")] += 1
    if ts is not None:
        by_span[(s[-1],"classified")] += 1
        five.append([list(S),[[t.numerator,t.denominator] for t in ts]])

path = "rudin57_short5_certificates_v1.json"
with open(path,"w") as f:
    json.dump({"four":certs,"five":five},f,separators=(",",":"))
print("Quartet descent:", dict(stats))
print("Five-pattern census (span, total, classified, unresolved):")
for d in range(4,19):
    a,k = by_span[d,"all"],by_span[d,"classified"]
    print(d,a,k,a-k)
print("Classified five-patterns with positive slopes:", [r for r in five if r[1]][:25])
print("Saved exact descent data and oriented lists:",path,flush=True)
```
