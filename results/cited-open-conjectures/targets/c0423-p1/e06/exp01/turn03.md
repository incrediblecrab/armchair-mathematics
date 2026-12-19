```python
from itertools import product
from math import gcd, isqrt
from fractions import Fraction
from collections import Counter
from sympy import factorint

F = {
    3:(1,1,1), 4:(1,0,1), 51:(1,1,13), 67:(1,1,17), 88:(1,0,22),
    123:(1,1,31), 132:(1,0,33), 163:(1,1,41), 187:(1,1,47),
    228:(1,0,57), 267:(1,1,67), 408:(1,0,102), 483:(7,7,19),
    532:(7,0,19), 708:(1,0,177), 1092:(13,0,21), 1428:(19,4,19),
    1848:(3,0,154)
}
active = {
    1:[4,67,88,163,187],
    3:[3,51,123,132,228,267,408,708],
    7:[187,532],
    21:[3,132,483,1092,1428,1848]
}
fac = {d:factorint(d) for d in F}
R8 = {d:{(a*x*x+b*x*y+c*y*y)%8 for x in range(8) for y in range(8)}
      for d,(a,b,c) in F.items()}

def leg(x,q):
    z = pow(x%q,(q-1)//2,q)
    return 0 if z == 0 else (1 if z == 1 else -1)

def split(d,r8,chars):
    s = (-1)**((r8-1)//2)
    for q,k in fac[d].items():
        if k%2 == 0:
            continue
        if q == 2:
            s *= 1 if r8 in (1,7) else -1
        else:
            s *= chars[q]*(-1)**(((q-1)//2)*((r8-1)//2))
    return s == 1

def witnesses(d,m):
    a,b,c = F[d]
    for y in range(isqrt(4*a*m//d)+1):
        z = 4*a*m-d*y*y
        t = isqrt(z)
        if t*t != z:
            continue
        for s in {t,-t}:
            x,rem = divmod(s-b*y,2*a)
            if rem == 0:
                assert a*x*x+b*x*y+c*y*y == m
                return x,y

for h,ds in active.items():
    # m=h*p, h=gcd(m,21), generic prime p. The old 3,7 restrictions
    # are (m/3)=-1 and (m/7)=+1 whenever the symbol is nonzero.
    qs = sorted({q for d in ds for q in fac[d] if q != 2})
    fixed = {q:z*leg(h,q) for q,z in ((3,-1),(7,1)) if h%q}
    free = sorted(set(qs)-fixed.keys())
    rules = {}
    print("\nh =",h,"; free characters (p/q) at",free,
          "; fixed characters",fixed,"; p mod 10 =",pow(h,-1,10))
    for d in ds:
        a,b,c = F[d]
        allowed8 = tuple(r for r in (1,3,5,7) if h*r%8 in R8[d])
        req = {}
        for q in fac[d]:
            if q == 2:
                continue
            e = a if a%q else c
            if h%q:
                req[q] = leg(e*h,q)
            else:
                req[q] = leg((d//q)*e*(h//q),q)
                assert req[q] != 0
        assert all(q not in fixed or fixed[q] == s for q,s in req.items())
        assert all(leg(-d,q)==1 for q in (3,7) if h%q==0 and d%q)
        rules[d] = allowed8,req
        print(" |D|",d,"p mod 8",allowed8,"signs",
              {q:s for q,s in req.items() if q not in fixed})
    hist = Counter()
    by8 = Counter()
    only = Counter()
    for r8,ss in product((1,3,5,7),product((1,-1),repeat=len(free))):
        ch = dict(fixed,**{})
        ch.update(zip(free,ss))
        matched = []
        for d,(allowed8,req) in rules.items():
            if r8 in allowed8 and all(ch[q] == v for q,v in req.items()):
                assert split(d,r8,ch)
                matched.append(d)
        hist[len(matched)] += 1
        if matched:
            by8[r8] += 1
        if len(matched)==1:
            only[matched[0]] += 1
    total = sum(hist.values())
    print(" covered cells / total:",total-hist[0],"/",total,
          "relative prime density",Fraction(total-hist[0],total),
          "; covered by p mod 8:",sorted(by8.items()),
          "; uniquely covered cells:",sorted(only.items()))
    exceptional = []
    for p in sorted(({3,7}|set(qs))-{2,5}):
        m = h*p
        if gcd(p,h)>1 or m%10!=1 or m<=11 or gcd(m,21)!=h:
            continue
        n = (m-1)//10
        if n%3 not in (1,2) or n%7 not in (0,1,2,5):
            continue
        exceptional.append((p,n,[(d,w) for d in ds if (w:=witnesses(d,m)) is not None]))
    print(" exceptional discriminant primes in branch (p,n,plane witnesses):",exceptional)
```
