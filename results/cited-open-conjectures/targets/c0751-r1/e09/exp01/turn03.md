```python
from collections import Counter
from functools import reduce
from itertools import product
from operator import or_

def mul(a,b):
    v = 0
    while b:
        j = b & -b
        v ^= a << (j.bit_length()-1)
        b ^= j
    return v

def divmod2(a,b):
    q = 0
    while a and a.bit_length() >= b.bit_length():
        j = a.bit_length()-b.bit_length()
        q |= 1 << j
        a ^= b << j
    return q,a

def gcd2(a,b):
    while b:
        a,b = b,divmod2(a,b)[1]
    return a

def root(v):
    assert not any(v >> j & 1 for j in range(1,v.bit_length(),2))
    return sum(((v >> j) & 1) << (j//2) for j in range(0,v.bit_length(),2))

def rev(v,D):
    assert v.bit_length() <= D+1
    return int(format(v, '0%db' % (D+1))[::-1],2)

Aex = (0x67f3,0x3f07e,0x618c3,0x3cf79e)
Bex = (0x618c3,0x3cf79e,0x67f30,0x3f07e0)
g0 = gcd2(Aex[0],Bex[0])
u,r = (root(divmod2(v,g0)[0]) for v in (Aex[0],Bex[0]))
d = max(u.bit_length(),r.bit_length())-1
ratios = {(a,b) for a,b in [(u,r),(r,u),(rev(u,d),rev(r,d)),(rev(r,d),rev(u,d))]}
print("sample's reduced first-column ratios and reversals:",
      sorted((hex(a),hex(b)) for a,b in ratios))

def recover(n,u,r):
    # U=a+bY, V=c+eY, c=rev_D(b), e=rev_D(a).
    # At the two x boundaries: a*rev_F(T1)=c*T0, F=n-2D.
    # Thus a=h*u, c=h*r, T0=f*u, rev_F(T1)=f*r.
    d = max(u.bit_length(),r.bit_length())-1
    for D in range(d,(n-d)//2+1):
        F = n-2*D
        for h in range(1,1<<(D-d+1)):
            a,c = mul(h,u),mul(h,r)
            b,e = rev(c,D),rev(a,D)
            aa,bb,cc,ee = (mul(v,v) for v in (a,b,c,e))
            for f in range(1,1<<(F-d+1)):
                t0,t1 = mul(f,u),rev(mul(f,r),F)
                A = tuple(mul(s,t) for s,t in ((aa,t0),(aa,t1),(bb,t0),(bb,t1)))
                if reduce(or_,A) != (1<<(n+1))-1:
                    continue
                B = tuple(mul(s,t) for s,t in ((cc,t0),(cc,t1),(ee,t0),(ee,t1)))
                if reduce(or_,B) == (1<<(n+1))-1:
                    yield A,B,(D,h,f,a,b,t0,t1)

for k in (10,11):
    found = {(A,B):params for u,r in ratios for A,B,params in recover(2*k+1,u,r)}
    print("k",k,"full-shadow pairs with these ratios, reciprocity and outer edge equation:",len(found))
    if k==10:
        print("sample recovered:",found.get((Aex,Bex)))
    print("A[2] cardinalities:",sorted(Counter(A[2].bit_count() for A,B in found).items()))
    for (A,B),p in sorted(found.items())[:2]:
        print("example",tuple(map(hex,A)),tuple(map(hex,B)),"parameters",p)
```
