```python
from itertools import product
from math import gcd, prod
from sympy import primerange

# Both unresolved classes admit a pair of conjugate factorizations over
# K=Q(sqrt(-2)). Seek a rank-<2 elliptic Chabauty cover over this field.
# Write s=u/v, the ratio of square roots at anchors b and b+51.
# Each listed K-linear form has norm 51 times a rational square, up to v^2.
D = (0,1)
def kmul(x,y):
    a,b=x; c,d=y
    return (a*c-2*b*d,a*d+b*c)
def form(L,u,v):
    (a,b),(c,d)=L
    return a*u+c*v,b*u+d*v

cases=[
    ((0,1,3,51,52,54),1,[(D,(7,0)),((7,0),D)],(3,51)),
    ((0,1,2,51,53,54),0,[((1,0),(0,5)),(D,(7,0))],(1,2))
]
for I,b,lines,indices in cases:
    # Algebraic norm of the product is a rational square, hence its
    # squareclass in K has a rational representative: z=(z+r)^2 /
    # Tr(z+r), r=+/-sqrt(Norm(z)), choosing nonzero trace.
    # At p outside 2*3*5*7*17 a line and its conjugate cannot both
    # vanish at a primitive (u,v) above p; all valuations are then even.
    # Multiplication by -2 is a K-square, so choose a positive d.
    candidates={prod(p for j,p in enumerate((2,3,5,7,17)) if mask>>j&1)
                for mask in range(32)}
    print("I",I,"K=Q(sqrt(-2)), anchors",(b,b+51),flush=True)
    for p,e in [(2,8),(3,4),(5,3),(7,3),(17,2),(13,2),(53,1)]+[
            (int(p),1) for p in primerange(11,100) if p not in (13,17,53)]:
        m=p**e
        sq={r*r%m for r in range(m)}
        sqK={((a*a-2*c*c)%m,2*a*c%m) for a,c in product(range(m),repeat=2)}
        keep=set()
        for u,v in [(r,1) for r in range(m)]+[(1,r) for r in range(0,m,p)]:
            if not all(51*((51+b-d)*v*v+(d-b)*u*u)%m in sq for d in I):
                continue
            L=[form(F,u,v) for F in lines]
            for (a0,a1),idx in zip(L,indices):
                assert a0*a0+2*a1*a1==(51+b-idx)*v*v+(idx-b)*u*u
            h,k=kmul(*L)
            keep.update(d for d in candidates if (d*h%m,d*k%m) in sqK)
        if candidates!=keep:
            print("  modulus",m,":",sorted(candidates),"->",sorted(keep),flush=True)
        candidates=keep
    print("surviving rational twists",sorted(candidates))
    for s in (1,-1):
        h,k=kmul(*(form(F,s,1) for F in lines))
        # Rational squareclass at the constant progression, for each root sign.
        def ksquare(a,b):
            from math import isqrt
            n=a*a+2*b*b
            r=isqrt(n)
            if r*r!=n: return False
            if not b:
                return (a>=0 and isqrt(a)**2==a) or (a<0 and a%2==0 and isqrt(-a//2)**2==-a//2)
            return any(a+t>=0 and (a+t)%2==0 and isqrt((a+t)//2)**2==(a+t)//2
                       for t in (r,-r))
        print("  s",s,"product",(h,k),"constant twists",[d for d in candidates if ksquare(d*h,d*k)])
```
