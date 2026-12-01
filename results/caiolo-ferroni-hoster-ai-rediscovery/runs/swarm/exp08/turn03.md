```python
from math import gcd
from functools import reduce

def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def add(*terms):
    out = [0]*max((len(f) for c,f in terms), default=0)
    for c,f in terms:
        for i,v in enumerate(f):
            out[i] += c*v
    return trim(out)

def prim(a):
    a = trim(a)
    d = reduce(gcd, a, 0)
    return tuple(v//d for v in a)

def rem(a,b):
    # Positive multiple of the rational polynomial remainder.
    while len(a) >= len(b):
        shift = len(a)-len(b)
        aa,bb = a[-1],b[-1]
        d = gcd(aa,bb)
        a = prim(add((abs(bb)//d,a),
                     (-(1 if bb>0 else -1)*(aa//d),(0,)*shift+b)))
    return a

def precedes(f,g):
    # With f real-rooted: g/f must have nonnegative linear slope and
    # only simple poles with negative residues. Check its signed PRS.
    if not f or not g:
        return True
    if not (len(f) <= len(g) <= len(f)+1 and f[-1]>0 and g[-1]>0):
        return False
    a = prim(f)
    b = rem(tuple(-v for v in g),a)
    while b:
        if len(a)!=len(b)+1 or b[-1]<=0:
            return False
        a,b = b, tuple(-v for v in rem(a,b))
    return True

def summed(fs):
    return add(*((1,f) for f in fs))

A,Q=[(1,)],[(1,)]
checks=0
for k in range(2,51):
    E=summed(Q)
    An=[summed(Q[i:]) for i in range(k)]
    Dn=[trim((0,)+summed(A[:i])) for i in range(k)]
    Qn=[add((1,a),(1,d)) for a,d in zip(An,Dn)]
    A,Q=An,Qn
    if k<5:
        continue
    P=[summed(Q[i:]) for i in range(k)]
    S=add(*[(k-1-i,f) for i,f in enumerate(Q)],(1,summed(Dn)))
    fs=P+[S]+Dn[1:]
    for i,f in enumerate(fs):
        assert precedes(E,f),(k,i,E,f)
    checks+=len(fs)
    if k==5:
        print("k=5: interlacer",E,"uniform suffixes",P,
              "marked-plus-coloop augmented gamma",S)
    if k in (6,12,24,36,50):
        print("k",k,"interlacer degree",len(E)-1,
              "oriented interlacings certified at this k",len(fs), flush=True)
print("exact signed-PRS certificates:",checks)
```
