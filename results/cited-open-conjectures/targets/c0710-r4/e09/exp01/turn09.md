```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd, prod
from sympy import factorint

S = (0,3,4,10,13)
witnesses = [(0,10,4),(0,13,4),(0,10,52),(0,78,54),(0,60,42)]

def components(x,E):
    c = [x-e for e in E]
    if 0 in c:
        c[c.index(0)] = prod(t for t in c if t)
    return c

def local(x,p):
    def code(k):
        v = 0
        while k%p == 0:
            k //= p
            v ^= 1
        return (4*v+(k%8)//2 if p==2 else
                2*v+int(pow(k%p,(p-1)//2,p)!=1))
    x=F(x)
    return code(x.numerator)^code(x.denominator)

def enlarge(H,v):
    H.update([h^v for h in H])

def local_image(E,p):
    w = 3 if p==2 else 2
    H = {0}
    def add(x):
        a,b,c = (local(z,p) for z in components(x,E))
        if a^b^c==0:
            enlarge(H,a|(b<<w))
    for e in E: add(e)
    for k in range(-4,12):
        if len(H)==1<<w: break
        for e in E:
            for j in range(1,max(9,p+1)):
                if j%p: add(e+j*F(p)**k)
    assert len(H)==1<<w
    return H

def sf(x):
    return (-1 if x<0 else 1)*prod(int(l) for l,k in factorint(abs(x)).items() if k%2)

for D,ws in zip(combinations(S,4),witnesses):
    dif=[i-D[0] for i in D[1:]]
    K=prod(dif)
    E=sorted(-K//i for i in dif)
    E=tuple(e-E[0] for e in E)
    P=sorted(map(int,factorint(2*prod(v-u for u,v in combinations(E,2)))))
    units=[(-1 if i&1 else 1)*prod(p for j,p in enumerate(P,1) if i>>j&1)
           for i in range(1<<(len(P)+1))]
    U=[(a,b) for a in units if a>0 for b in units]
    sizes=[len(U)]
    for p in P:
        H=local_image(E,p)
        w=3 if p==2 else 2
        U=[(a,b) for a,b in U if (local(a,p)|(local(b,p)<<w)) in H]
        sizes.append(len(U))
    pairs=[tuple(map(sf,components(x,E)[:2])) for x in ws]
    generated={(1,1)}
    for a,b in pairs:
        generated.update([(sf(c*a),sf(d*b)) for c,d in generated])
    assert generated==set(U) and len(U)==8
    print("omitted",next(iter(set(S)-set(D))),"roots",E,"sieve primes",P,
          "counts after real and successive finite places",sizes,
          "global generating square-class pairs",pairs)

placements={(tuple(sorted(a+i*g for i in S))) for g in range(-4,5) if g
            for a in range(57) if all(0<=a+i*g<57 for i in S)}
print("distinct shifts/dilations/reversals inside 57 positions",len(placements))
```
