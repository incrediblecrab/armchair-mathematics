```python
from decimal import Decimal, localcontext
from math import isqrt
from itertools import groupby

# Independent certificate in y, with x=(1+y)/sqrt(y), 0<y<1.
# If the hub-to-tip handle has d edges, the hub-to-hub distance is 2d+2.
# Eliminating the handle gives F(y) +/- y^(d+2) J(y) in the two sectors.
# Each sector has at most one eigenvalue above 2: deleting its hub leaves
# only isolated leaves, finite paths, and (in the symmetric sector) a
# folded finite path, all of radius <2. Opposite endpoint signs thus suffice.
def horner(C, y):
    p = C[-1]
    for v in reversed(C[:-1]):
        p = p*y + v
    return p

def dh(C):
    return tuple(i*v for i,v in enumerate(C) if i)

def certified_gap(d, F, J, start, bits):
    m, Q = d+2, 1 << bits
    assert len(F) == len(J)
    def homogeneous(C, a):
        v = C[-1]
        for j,c in enumerate(reversed(C[:-1]), 1):
            v = v*a + (c << (j*bits))
        return v
    def sign_at(a, s):
        return ((homogeneous(F,a) << (m*bits))
                + s*pow(a,m)*homogeneous(J,a))
    def scaled_x_floor(a):
        return isqrt(Q*(Q+a)**2//a)
    def sector(s):
        with localcontext() as ctx:
            ctx.prec = bits//3 + 40
            y = Decimal(1)/start
            tol = Decimal(1)/(32*Q)
            for _ in range(40):
                ym = y**(m-1)
                j = horner(J,y)
                val = horner(F,y) + s*ym*y*j
                deriv = horner(dh(F),y) + s*ym*(m*j+y*horner(dh(J),y))
                step = val/deriv
                y -= step
                if abs(step) < tol: break
            a = int(y*Q)
        lo,hi = a-1,a+2
        assert 0<lo<hi<Q and sign_at(lo,s)>0>sign_at(hi,s)
        return scaled_x_floor(hi),scaled_x_floor(lo)+1
    R,r = sector(1),sector(-1)
    return R[0]-r[1],R[1]-r[0]

wins=[]
closest_comets=None
for h in range(15,100):
    n=2*h+1
    B=max((k-1)**(n-2*k-2) for k in range(3,h))
    bits=max(128,(B.bit_length()+1)//2+80)
    Q=1<<bits
    gaps=[]
    for k in range(3,h):
        c=k-1
        lo,hi=certified_gap(h-k-1,(1,-c),(-c,1),c,bits)
        gaps.append((lo,hi,k))
    gaps.sort()
    gl,gu,k=gaps[0]
    assert 0<gl<gu<gaps[1][0]
    # k=0,1 are paths; k=2 is the double fork (paper, Lemma 5.1).
    assert gu*(n+1)**2<12*Q and gu*(n-3)**2<4*Q
    wins.append((n,k))
    runner=gaps[1]
    if closest_comets is None or runner[0]*closest_comets[1]<closest_comets[0]*gu:
        closest_comets=(runner[0],gu,n,k,runner[2])
    if h in (15,16,17):
        # Five hub leaves and one pendant two-edge path give root response
        # 5/x + x/(x^2-1). Clearing its denominators gives these cubics.
        d=h-8
        lo,hi=certified_gap(d,(1,-4,-5,-5),(-5,-5,-4,1),5,bits)
        print("n,d,k; exact gap-ratio bracket / 10^9:",
              n,d,k,lo*10**9//gu,-(-hi*10**9//gl))
print("Unique optimal k by inclusive odd-order ranges:")
for k,group in groupby(wins,key=lambda z:z[1]):
    ns=[n for n,_ in group]
    print((min(ns),max(ns),k),end=" ")
print()
print("odd orders certified:",len(wins))
```
