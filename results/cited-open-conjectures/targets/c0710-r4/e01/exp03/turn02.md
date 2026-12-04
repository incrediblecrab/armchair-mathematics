```python
from fractions import Fraction as F
from math import gcd, isqrt, prod
from bisect import bisect_left
from sympy import factorint, isprime

# Finish the seven classes that exceeded the first run's root cap.
jobs = [((2,3,6),36,[11,13]), ((1,2,4),8,[11,13]),
        ((1,3,7),21,[11,13]), ((1,2,15),30,[6])]

def point(I,d,m):
    e = [d//i for i in I]
    A,B = sum(e),sum(e[i]*e[j] for i,j in [(0,1),(0,2),(1,2)])
    def add(P,Q):
        if P is None: return Q
        if Q is None: return P
        x,y = P
        z,w = Q
        if z == x and w == -y: return None
        s = (3*x*x+2*A*x+B)/(2*y) if z == x else (w-y)/(z-x)
        t = s*s-A-x-z
        return t,s*(x-t)-y
    if I == (1,2,15):
        S,R = (F(720),F(19950)),(F(34),F(-336))
        for _ in range(m): S = add(S,R)
    else:
        R,S = (F(0),F(isqrt(prod(e)))),None
        for _ in range(m): S = add(S,R)
    x,y = S
    assert y*y == prod(x+t for t in e)
    f = x/d
    return f.numerator,f.denominator

def factor_step(q,planted):
    parts = [q]
    for j,x in enumerate(planted):
        for y in planted[:j]:
            for z in (x-y,x+y):
                new = []
                for n in parts:
                    g = gcd(z,n)
                    new.extend((g,n//g) if 1 < g < n else (n,))
                parts = new
    out = {}
    for n in set(parts):
        for p,e in factorint(n,limit=12000).items():
            p = int(p)
            assert p < 2**64 and isprime(p)
            out[p] = out.get(p,0)+int(e)*parts.count(n)
    assert prod(p**e for p,e in out.items()) == q
    return out

def min_five(q,r,fac):
    # The complete CRT root set is (a+b) mod q, one pair per root.
    halves = [[0],[0]]
    assert gcd(q,r) == 1
    for p,e in sorted(fac.items()):
        n = p**e
        loc = {r%n,(-r)%n}
        if p == 2 and e >= 3:
            loc |= {(z+n//2)%n for z in loc}
        lift = (q//n)*pow(q//n,-1,n)
        shifts = [z*lift%q for z in loc]
        j = int(len(halves[0]) > len(halves[1]))
        halves[j] = [(x+y)%q for x in halves[j] for y in shifts]
    a,b = halves
    b.sort()
    bb = [z-q for z in b]+b
    h = len(a)*len(b)
    nb = (h+32767)//32768
    tail,first = [],[]
    best = None
    count = 0
    for j in range(nb+1):
        if j < nb:
            lo,hi = q*j//nb,q*(j+1)//nb
            chunk = []
            for x in a:
                i = bisect_left(bb,lo-x)
                k = bisect_left(bb,hi-x,i)
                chunk.extend(x+y for y in bb[i:k])
            chunk.sort()
            count += len(chunk)
            first.extend(chunk[:4-len(first)])
        else:
            assert count == h and len(first) == 4
            chunk = [x+q for x in first]
        w = tail+chunk
        for x,y in zip(w,w[4:]):
            delta = (y-x)*(y+x)
            if best is None or delta < best[0]:
                best = (delta,x,y)
        tail = w[-4:]
    delta,x,y = best
    assert (x*x-r*r)%q == (y*y-r*r)%q == delta%q == 0
    return h,delta//q+1,x,y

for I,d,ms in jobs:
    for m in ms:
        u,v = point(I,d,m)
        terms = [v+i*u for i in (0,)+I]
        planted = [isqrt(z) for z in terms]
        assert [x*x for x in planted] == terms
        q = abs(u)
        h,N5,x,y = min_five(q,planted[0],factor_step(q,planted))
        rh = 3*h-(2 if h%2 else 1)
        Nh = 1+(rh*rh-1)//24
        # For 5 <= k <= h, N5 >= Nh suffices. For k > h,
        # t=floor((k-1)/h)>=1: square span/q >= t^2*q,
        # whereas benchmark span < 3*k^2/8 <= 3*(t+1)^2*h^2/8.
        clear = N5 >= Nh and 2*q >= 3*h*h
        print("I,m =",I,m,"q =",q,"residue =",v%q,"h =",h,
              "min length for 5 =",N5,"endpoint roots =",x,y,
              "benchmark length for h =",Nh,"all N clear =",clear,flush=True)
```
