```python
from itertools import combinations
from math import gcd, isqrt, prod
from fractions import Fraction
from shutil import which
from importlib.util import find_spec
from sympy import factorint

S = (0, 3, 4, 10, 13)

def span_add(H, v):
    if v in H:
        return False
    H.update([h ^ v for h in H])
    return True

def local(n, p):
    def unit(k):
        assert k
        v = 0
        while k % p == 0:
            k //= p
            v ^= 1
        if p == 2:
            return 4*v + (k % 8)//2
        return 2*v + int(pow(k % p, (p-1)//2, p) != 1)
    return unit(n.numerator) ^ unit(n.denominator)

def components(x, roots):
    t = [x-e for e in roots]
    if 0 in t:
        j = t.index(0)
        t[j] = prod(u for u in t if u)
    return t

def local_image(roots, p):
    bits = 3 if p == 2 else 2
    H = {0}
    def add(x):
        c = [local(z, p) for z in components(x, roots)]
        if c[0] ^ c[1] ^ c[2] == 0:
            span_add(H, c[0] | (c[1] << bits))
    for e in roots:
        add(e)
    # Samples near every branch point, allowing both parities of valuation.
    for k in range(-4, 12):
        if len(H) == 1 << bits:
            break
        step = Fraction(p)**k
        for e in roots:
            for u in range(1, max(9, p+1)):
                if u % p:
                    add(e+u*step)
    assert len(H) == 1 << bits, (roots, p, H)
    return H

def model(D):
    dif = [j-D[0] for j in D[1:]]
    K = prod(dif)
    E = sorted(-K//u for u in dif)
    G = gcd(E[1]-E[0], E[2]-E[0])
    h = prod(p**(k//2) for p,k in factorint(G).items())
    return tuple((e-E[0])//h**2 for e in E)

def bounds(D):
    E = model(D)
    P = sorted(factorint(2*prod(v-u for u,v in combinations(E,2))))
    images = [local_image(E,p) for p in P]
    units = [(-1 if k&1 else 1)*prod(p for j,p in enumerate(P,1) if k>>j&1)
             for k in range(1 << (len(P)+1))]
    lc = [[local(b,p) for b in units] for p in P]
    width = len(P)+1
    sel = {i | (j << width) for i in range(0,len(units),2) for j in range(len(units))
           if all((L[i] | (L[j] << (3 if p==2 else 2))) in H
                  for p,L,H in zip(P,lc,images))}
    # b1>0 is exactly the real-place condition for these sorted roots.
    def glob(n):
        k = abs(n.numerator*n.denominator)
        v = int(n<0)
        for t,p in enumerate(P,1):
            while k % p == 0:
                k //= p
                v ^= 1<<t
        assert isqrt(k)**2 == k
        return v
    known = {0}
    witnesses = []
    def record(x):
        a,b,_ = components(x,E)
        c = glob(a) | (glob(b)<<width)
        assert c in sel
        if span_add(known,c):
            witnesses.append(str(x))
    for e in E:
        record(e)
    for d in range(1,11):
        if known == sel:
            break
        for n in range(0, E[-1]*d*d+10001):
            if gcd(n,d) != 1:
                continue
            z = prod(n-e*d*d for e in E)
            if z > 0 and isqrt(z)**2 == z:
                record(Fraction(n,d*d))
                if known == sel:
                    break
    lo = len(known).bit_length()-3
    hi = len(sel).bit_length()-3
    print("D",D,"roots",E,"bad+2",P,"Selmer size",len(sel),
          "rank bounds",(lo,hi),"independent Kummer x",witnesses)
    return lo,hi

r = [bounds(D) for D in combinations(S,4)]
print("Jacobian rank bounds",tuple(map(sum, zip(*r))))
print("local arithmetic tools", {x:which(x) for x in ("sage","gp","magma")},
      "cypari2",bool(find_spec("cypari2")))
```
