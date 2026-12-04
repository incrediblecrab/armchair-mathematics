```python
from collections import Counter
from functools import cache
from itertools import product
from fractions import Fraction
from math import comb

T = ((1,8), (1,7), (2,7), (2,6), (3,6), (3,5))
Z = (0,)*6
v = (0,1,0,-1,0,1)

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def B(h):
    a,b,c,d,e,f = h
    return (b,-a-c,b+d,-c-e,d+f,-e)
def Binv(u):
    a,b,c,d,e,f = u
    return (-b+d-f,a,-d+f,c-a,-f,e-c+a)
assert B(v) == (1,0,0,0,0,0)

def p(i,j):
    return chord(*sorted((i,j)))

@cache
def chord(i,j):
    if j-i in (1,8):
        return {Z:1}
    if (i,j) in T:
        return {tuple(int(k==T.index((i,j))) for k in range(6)):1}
    for k,(a,b) in enumerate(T):
        if i<a<j<b or a<i<b<j:
            out = Counter()
            for left,right in ((p(i,a),p(j,b)), (p(i,b),p(j,a))):
                for u,cu in left.items():
                    for w,cw in right.items():
                        z = list(add(u,w))
                        z[k] -= 1
                        out[tuple(z)] += cu*cw
            return out
    raise AssertionError((i,j))

def normalized(i,j):
    raw = {Binv(u):c for u,c in p(i,j).items()}
    low = tuple(map(min,zip(*raw)))
    g = B(low)
    H = {sub(h,low):c for h,c in raw.items()}
    assert {add(g,B(h)):c for h,c in H.items()} == p(i,j)
    return g,H

g0,H0 = normalized(0,4)
g1,H1 = normalized(0,5)
g2,H2 = normalized(1,4)
up = tuple(all(h[k]<=h[k+1] for h in H0) for k in range(5))
def allowed(h):
    return all((a<=b if inc else a>=b) for a,b,inc in zip(h,h[1:],up))
assert H0 == {h:1 for h in product(range(2),repeat=6) if allowed(h)}
S = Counter()
for u,cu in H1.items():
    for w,cw in H2.items():
        S[add(u,w)] += cu*cw
print("g04,g05,g14:",g0,g1,g2,"up:",up)
print("factor term counts:",len(H0),len(H1),len(H2),
      "short-product distinct shifts / total weight:",len(S),sum(S.values()))

def run(m):
    @cache
    def long(h):
        if min(h)<0 or max(h)>m or not allowed(h):
            return 0
        n = comb(m,h[0])
        for a,b,inc in zip(h,h[1:],up):
            n *= comb(m-a,b-a) if inc else comb(a,b)
        return n

    @cache
    def coeff(h):
        return sum(mult*long(sub(h,s)) for s,mult in S.items())

    best = None
    witness = None
    for t in (1,m//4,m//2,m-1):
        active = failures = equal = 0
        local = None
        for d in product((-1,0,1), repeat=6):
            h = tuple(t+x for x in d)
            a,b,c = (coeff(sub(h,v)),coeff(h),coeff(add(h,v)))
            if a*c:
                active += 1
                failures += b*b < a*c
                equal += b*b == a*c
                ratio = Fraction(b*b,a*c)
                if local is None or ratio < local:
                    local = ratio
                if best is None or ratio < best:
                    center = add(add(tuple(m*x for x in g0),add(g1,g2)),B(h))
                    best,witness = ratio,(t,d,h,center,(a,b,c),b*b-a*c)
        print("m,t",m,t,"tested",3**6,"positive endpoints",active,
              "fail/equal (positive endpoints)",failures,equal,"min ratio",local)
    print("closest [t,delta,h,Laurent center,triple,minor]:",witness,flush=True)
    long.cache_clear()
    coeff.cache_clear()

for m in (12,24,48,96):
    run(m)
```
