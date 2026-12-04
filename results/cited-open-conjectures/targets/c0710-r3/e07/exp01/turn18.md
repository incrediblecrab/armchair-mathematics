```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod

# Compact standalone certificates for the five rank-zero quotients.
# Each row gives the ordered index pairs over X=0,B,C; the pole;
# X(infinity); B,C; the root used for descent; and a good reduction prime.
rows = [
    (((2,9),(0,10),(27,34)),30,-50,-1,-2500,0,11),
    (((0,35),(3,30),(5,27)),15,6,-4,-9,0,7),
    (((10,15),(0,18),(25,42)),30,-6,-1,-36,0,11),
    (((0,16),(17,50),(18,25)),20,9,17,81,17,5),
    (((18,25),(0,26),(27,50)),30,-2,-1,-4,0,5),
]
def square(n):
    return n >= 0 and isqrt(n)**2 == n
def squareclasses(n):
    p=2; ds=[1]; n=abs(n)
    while p*p<=n:
        if n%p==0:
            ds += [p*x for x in ds]
            while n%p==0: n//=p
        p+=1
    if n>1: ds += [n*x for x in ds]
    return set(ds)|{-x for x in ds}
def image(a,b,mods):
    keep=squareclasses(b)
    for d in tuple(keep):
        f=b//d
        if d<0 and f<0 and (a<=0 or a*a<4*b):
            keep.remove(d)
            continue
        for m in mods:
            qr={x*x%m for x in range(m)}
            # At a prime power, at least one coordinate of a primitive
            # pair is a unit. Normalize either coordinate to 1.
            if not any((c*x**4+a*x*x+e)%m in qr
                       for c,e in ((d,f),(f,d)) for x in range(m)):
                keep.remove(d)
                break
    return tuple(sorted(keep))
def solve(a,b,c):
    if not a:
        assert b
        return {F(-c,b)}
    d=b*b-4*a*c
    return {F(-b+j,2*a) for j in (isqrt(d),-isqrt(d))} if square(d) else set()
placements=set()
for pairs,pole,K,B,C,r,p in rows:
    seed=tuple(sorted(x for pair in pairs for x in pair))
    i,j=pairs[0]
    for root,(v,w) in zip((0,B,C),pairs):
        assert -K*(i+j)+2*root*pole == -(K-root)*(v+w)
        assert K*i*j-root*pole**2 == (K-root)*v*w
    y2=K*(K-B)*(K-C)
    assert y2>0 and square(y2)
    u,v=[z for z in (0,B,C) if z!=r]
    a,b=2*r-u-v,(r-u)*(r-v)
    mods=(3,5,17,64)
    for size in range(len(mods)+1):
        for chosen in combinations(mods,size):
            I=image(a,b,chosen)
            J=image(-2*a,a*a-4*b,chosen)
            if len(I)*len(J)==4: break
        else: continue
        break
    assert len(I)*len(J)==4
    qr={k*k%p for k in range(1,p)}
    assert B*C*(B-C)%p
    count=1+sum(1 if not (n:=x*(x-B)*(x-C)%p) else 2*int(n in qr) for x in range(p))
    assert count==8
    # Add P=(K,sqrt(y2)) to each of the three 2-torsion points.
    xs={0,B,C,K}
    for root in (0,B,C):
        slope=F(isqrt(y2),K-root)
        xs.add(slope*slope+B+C-K-root)
    assert len(xs)==5
    ts={F(pole)}
    for x in xs:
        ts|=solve(K-x,-K*(i+j)+2*x*pole,K*i*j-x*pole*pole)
    h=F(K*(i+j)-2*K*pole,1) if False else solve(0,-K*(i+j)+2*K*pole,K*i*j-K*pole*pole).pop()
    assert ts==set(seed)|{h,F(pole)}
    for t in ts:
        vals=[t.denominator*n-t.numerator for n in seed]
        c=next(y for y in vals if y)
        assert any(not square(c*y) for y in vals)
    here={tuple(left+g*n for n in oriented)
          for oriented in (seed,tuple(seed[-1]-n for n in reversed(seed)))
          for g in range(1,56//seed[-1]+1) for left in range(57-g*seed[-1])}
    assert not placements&here
    placements|=here
    print(seed, "descent (a,b)",(a,b),"moduli",chosen,"images bounded by",I,J,
          "good p and count",(p,count),"torsion x",sorted(map(str,xs)),
          "additional finite t",str(h),pole,"placements",len(here))
print("Distinct impossible six-index placements in [0,56]:",len(placements))
bench=tuple(i for i in range(58) if square(1+24*i))
print("Benchmark hits in [0,56]:",bench[:-1],"next index:",bench[-1])
```
