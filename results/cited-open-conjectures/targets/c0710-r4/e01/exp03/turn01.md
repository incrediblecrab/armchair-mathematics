```python
from fractions import Fraction as F
from math import gcd, isqrt, prod
from functools import lru_cache
from sympy import factorint, isprime

curves = [((2,3,6),36), ((1,2,4),8), ((1,3,7),21),
          ((1,2,5),10), ((1,2,15),30)]

def points(I,d):
    e = [d//i for i in I]
    A, B = sum(e), e[0]*e[1]+e[0]*e[2]+e[1]*e[2]
    def add(P,Q):
        if P is None: return Q
        if Q is None: return P
        x,y = P
        z,w = Q
        if x == z and y == -w: return None
        s = (3*x*x+2*A*x+B)/(2*y) if x == z else (w-y)/(z-x)
        t = s*s-A-x-z
        return t, s*(x-t)-y
    if I == (1,2,15):
        P = F(720),F(19950)
        R = F(34),F(-336)
        yield 0,P
        for sign in (-1,1):
            S = P
            for m in range(1,7):
                S = add(S,(R[0],sign*R[1]))
                yield sign*m,S
    else:
        P = F(0),F(isqrt(prod(e)))
        D, S = add(P,P), P
        for m in range(1,14,2):
            yield m,S
            S = add(S,D)

def factors(q,planted):
    parts = [q]
    for j,x in enumerate(planted):
        for y in planted[:j]:
            for z in (x-y,x+y):
                new = []
                for n in parts:
                    g = gcd(z,n)
                    if 1 < g < n: new.extend((g,n//g))
                    else: new.append(n)
                parts = new
    out = {}
    for n in set(parts):
        for p,e in factorint(n,limit=12000).items():
            p = int(p)
            if p >= 2**64 or not isprime(p): return None
            out[p] = out.get(p,0)+int(e)*parts.count(n)
    assert prod(p**e for p,e in out.items()) == q
    return out

def baseline_root(k):
    return 3*k-(2 if k%2 else 1)

def scan(q,v,fac):
    r = isqrt(v)
    local = []
    for p,e in fac.items():
        n = p**e
        a = {r%n,(-r)%n}
        if p == 2 and e >= 3:
            a |= {(x+n//2)%n for x in a}
        local.append((n,sorted(a)))
    h = prod(len(a) for _,a in local)
    if h > 65536: return ("root cap",h)
    roots = [0]
    M = 1
    for n,a in local:
        inv = pow(M,-1,n)
        roots = [x+M*((y-x)*inv%n) for x in roots for y in a]
        M *= n
    roots.sort()
    assert M == q and all(x*x%q == v%q for x in roots)
    # A k-root block has width in roots >= t*q, t=floor((k-1)/h).
    # Its square span / q is then >= t^2*q; benchmark span < 3*k^2/8.
    if 8*q <= 3*h*h: return ("density bound inconclusive",h)
    t = 1
    while 8*q*t*t < 3*h*h*(t+1)**2: t += 1
    K = t*h
    sq = [(x+j*q)**2 for j in range(max(t+1,2+(4//h))) for x in roots]
    @lru_cache(None)
    def minimum(k):
        delta,j = min((sq[i+k-1]-sq[i],i) for i in range(h))
        assert delta%q == 0
        return delta//q,j
    def check(lo,hi):
        span,j = minimum(lo)
        if 24*span >= baseline_root(hi)**2-1: return
        if lo == hi:
            N = max(6,span+1)
            a = sq[j]
            rr = [isqrt(w) for w in sq[j:j+lo]]
            b = isqrt(1+24*(N-1))
            bench = (b+5)//6+(b+1)//6
            assert bench < len(rr) and all(0 <= x*x-a < N*q and (x*x-a)%q == 0 for x in rr)
            raise RuntimeError(("COUNTEREXAMPLE",N,q,a,rr,bench))
        mid = (lo+hi)//2
        check(lo,mid)
        check(mid+1,hi)
    lo = 5
    while lo <= K:
        hi = min(K,2*lo-1)
        check(lo,hi)
        lo = hi+1
    return ("all N clear",h,K,minimum(5)[0]+1)

seen = {(24,1),(120,49)}
for I,d in curves:
    print("I =",I,"; scan columns: status, roots/period, last k needing test, shortest length for 5 hits")
    for m,S in points(I,d):
        if S is None: continue
        x,y = S
        assert y*y == prod(x+d//i for i in I)
        f = x/d
        u,v = f.numerator,f.denominator
        if abs(u) <= 1: continue
        q = abs(u)
        terms = [v+i*u for i in (0,)+I]
        assert min(terms) >= 0
        planted = [isqrt(z) for z in terms]
        assert [r*r for r in planted] == terms
        key = q,v%q
        if I == (2,3,6) and m == 3:
            print("seed:",u,v,[(i,isqrt(v+i*u)) for i in range(7) if isqrt(v+i*u)**2 == v+i*u])
        if key in seen:
            print(m,"known/repeated",key)
            continue
        seen.add(key)
        fac = factors(q,planted)
        label = q if q.bit_length() <= 75 else f"{q.bit_length()}-bit q"
        print(m,label,scan(q,v,fac) if fac else "factorization not certified",flush=True)
```
