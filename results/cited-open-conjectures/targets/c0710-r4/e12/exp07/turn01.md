```python
from fractions import Fraction as F
from math import isqrt, prod, lcm
from collections import Counter
from itertools import product
from sympy import primerange

# With t=q/a, X=714t and Y=714*z2*z7*z51/z0^3 give
# Y^2=(X+357)(X+102)(X+14). The origin maps to R=(0,714);
# subtracting R from this morphism gives a group homomorphism.
D = 714
c = (357, 102, 14)
A = sum(c)
B = c[0]*c[1] + c[0]*c[2] + c[1]*c[2]
R = (F(0), F(D))
def image(z):
    u,v,w,s = z
    P = (D*F(v*v-u*u, 2*u*u), D*F(v*w*s, u**3))
    assert P[1]**2 == prod(P[0]+k for k in c)
    return P
P = image((1,7,13,35))
Q = image((11,19,31,79))
box = range(-20,21)
keys = list(product((1,-1),(1,-1),box,box))
anchors = (0,2,7,51)
indices = range(-25,77)
def bit(i):
    return 1 << (i+25)
anchor_mask = sum(map(bit,anchors))
full = sum(map(bit,indices))
possible = [full]*len(keys)

def tables(p=None):
    def red(x):
        return x if p is None else x % p
    def point(T):
        if p is None:
            return T
        return tuple(v.numerator*pow(v.denominator,-1,p)%p for v in T)
    def neg(T):
        return None if T is None else (T[0],red(-T[1]))
    def add(T,U):
        if T is None: return U
        if U is None: return T
        x,y = T
        u,v = U
        if x == u:
            if red(y+v) == 0: return None
            n,d = 3*x*x+2*A*x+B,2*y
        else:
            n,d = v-y,u-x
        s = n/d if p is None else n*pow(d,-1,p)%p
        w = red(s*s-A-x-u)
        return w,red(s*(x-w)-y)
    def multiples(T):
        L = [None]
        for _ in range(20):
            L.append(add(L[-1],T))
        return [neg(V) for V in reversed(L[1:])] + L
    r = point(R)
    def offsets(T,shift):
        T = point(T)
        out = {}
        for sign,V in ((1,T),(-1,neg(T))):
            L = multiples(add(V,neg(r)))
            out[sign] = [add(r,U) for U in L] if shift else L
        return out
    return add,offsets(P,True),offsets(Q,False)

# Every sign choice gives one of the two product signs for each seed.
# A nonsquare at any good prime is an exact rejection. At a pole
# no indices are rejected; rational square tests resolve survivors.
for p in map(int,primerange(19,501)):
    add,L,M = tables(p)
    squares = {i*i%p for i in range(p)}
    masks = [sum(bit(i) for i in indices if (1+i*t)%p in squares)
             for t in range(p)]
    invD = pow(D,-1,p)
    for k,(sp,sq,m,n) in enumerate(keys):
        if possible[k] == anchor_mask: continue
        T = add(L[sp][m+20],M[sq][n+20])
        if T is not None:
            possible[k] &= masks[T[0]*invD%p]
assert all(mask & anchor_mask == anchor_mask for mask in possible)

def square(x):
    return x >= 0 and isqrt(x)**2 == x
windows = {N:[(h,((1<<N)-1) << (h+25)) for h in range(52-N,1)]
           for N in (70,77)}
benchmark = {N:sum(square(1+24*i) for i in range(N)) for N in windows}
print("benchmark",benchmark)
add,L,M = tables()
exact_cache = {}
def progression(t):
    roots = []
    for i in anchors:
        v = 1+i*t
        assert square(v.numerator) and square(v.denominator)
        roots.append(F(isqrt(v.numerator),isqrt(v.denominator)))
    u = lcm(*(r.denominator for r in roots))
    z = [int(u*r) for r in roots]
    a,q = 4*z[0]**2, 2*(z[1]**2-z[0]**2)
    assert F(q,a) == t
    return a,q
hist = {N:Counter() for N in windows}
nonseed = {N:Counter() for N in windows}
top = {N:{} for N in windows}
best_new = {N:(0,None) for N in windows}
nskip = 0
for key,mask in zip(keys,possible):
    sp,sq,m,n = key
    t = None
    if mask != anchor_mask:
        T = add(L[sp][m+20],M[sq][n+20])
        assert T is not None  # z0=0 would require 7/2 to be a rational square
        t = T[0]/D
        if t == 0:
            nskip += 1
            continue
        if t not in exact_cache:
            a,q = progression(t)
            exact_cache[t] = sum(bit(i) for i in indices if square(a+i*q))
        hit = exact_cache[t]
        assert hit & mask == hit
    else:
        hit = anchor_mask
    assert hit & anchor_mask == anchor_mask
    for N,W in windows.items():
        scores = [(h,(hit & w).bit_count()) for h,w in W]
        best = max(v for h,v in scores)
        hs = [h for h,v in scores if v == best]
        hist[N][best] += 1
        if t not in (P[0]/D,Q[0]/D):
            nonseed[N][best] += 1
            if best > best_new[N][0]:
                best_new[N] = (best,(key,hs[0],[i for i in range(hs[0],hs[0]+N) if hit & bit(i)]))
        if best >= benchmark[N] and t not in top[N]:
            a,q = progression(t)
            h = hs[0]
            cert = [(i-h,isqrt(a+i*q)) for i in range(h,h+N) if square(a+i*q)]
            assert len(cert) == best
            top[N][t] = (key,best,hs,a,q,cert)
print("sign/coefficient tuples",len(keys),"zero step",nskip,
      "resolved to just anchors by modular tests",possible.count(anchor_mask))
for N in windows:
    print("N",N,"best-window histogram",sorted(hist[N].items()),
          "excluding both seed ratios",sorted(nonseed[N].items()))
    print("best nonseed (score, ((signP,signQ,m,n), h, anchor-relative hits))",best_new[N])
    print("distinct tie-or-better ratios",len(top[N]))
    for t,record in top[N].items():
        print("q/a",t,"((signP,signQ,m,n), score, best starts h, a, q, first-window certificate)",record)
```
