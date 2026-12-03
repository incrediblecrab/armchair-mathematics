```python
from itertools import product
from math import isqrt, prod
from sympy import primerange

M = 1549522252122998353200
A, B = 2605, 10404

def add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z:
        if (y+w)%p==0: return None
        h=(3*x*x+2*A*x+B)*pow(2*y,-1,p)%p
    else:
        h=(w-y)*pow(z-x,-1,p)%p
    v=(h*h-A-x-z)%p
    return v,(h*(x-v)-y)%p

def mul(n,P,p):
    R=None
    while n:
        if n&1: R=add(R,P,p)
        P=add(P,P,p)
        n//=2
    return R

def kmul(x,y):
    a,b=x; c,d=y
    return a*c-2*b*d,a*d+b*c

def kmultiline(L,u,v):
    (a,b),(c,d)=L
    return a*u+c*v,b*u+d*v

def ksquare(a,b):
    n=a*a+2*b*b
    r=isqrt(n)
    if r*r!=n: return False
    if b==0:
        return (a>=0 and isqrt(a)**2==a) or (a<0 and a%2==0 and isqrt(-a//2)**2==-a//2)
    if (r+a)%2: return False
    t=isqrt((r+a)//2)
    return t>0 and t*t==(r+a)//2 and b%(2*t)==0

D=(0,1)
cases=[
    ((0,1,3,51,52,54),1,[(D,(7,0)),((0,5),(1,0))],(3,51)),
    ((0,1,2,51,53,54),0,[((1,0),(0,5)),(D,(7,0))],(1,2))
]
for I,b,lines,indices in cases:
    for L,idx in zip(lines,indices):
        (h,k),(j,l)=L
        assert (h*h+2*k*k,2*h*j+4*k*l,j*j+2*l*l)==(idx-b,0,51+b-idx)
    print("I",I,"verified norm forms at",indices,flush=True)
    candidates={prod(p for j,p in enumerate((2,3,5,7,17)) if mask>>j&1)
                for mask in range(32)}
    constant={}
    for s in (1,-1):
        h,k=kmul(*(kmultiline(F,s,1) for F in lines))
        constant[s]=[d for d in sorted(candidates) if ksquare(d*h,d*k)]
        print("  constant root ratio",s,"product",(h,k),"twists",constant[s])
    stages=[(2,8),(3,4),(5,3),(7,3),(17,2),(13,2),(53,1)]
    stages += [(int(p),1) for p in primerange(11,180) if p not in (13,17,53)]
    plain=candidates.copy()
    mw=candidates.copy()
    for p,e in stages:
        m=p**e
        sq={r*r%m for r in range(m)}
        sqK={((a*a-2*c*c)%m,2*a*c%m) for a,c in product(range(m),repeat=2)}
        # Where 2*M*G reduces to O, turn 7 forces zero slope modulo p.
        # Consequently both anchor roots are units with u/v = +/-1 mod p.
        fixed=(2*B*(A*A-4*B)%p!=0 and (102*53)%p!=0 and
               mul(2*M,(-726%p,31350%p),p) is None)
        keep=set()
        keepmw=set()
        for u,v in [(r,1) for r in range(m)]+[(1,r) for r in range(0,m,p)]:
            if not all(51*((51+b-d)*v*v+(d-b)*u*u)%m in sq for d in I):
                continue
            h,k=kmul(*(kmultiline(F,u,v) for F in lines))
            ok={d for d in plain if (d*h%m,d*k%m) in sqK}
            keep.update(ok)
            if not fixed or (u*u-v*v)%p==0:
                keepmw.update(ok & mw)
        if plain!=keep or mw!=keepmw:
            print("  modulus",m,"zero slope forced mod p:",fixed,
                  "local only",sorted(keep),"with MW",sorted(keepmw),flush=True)
        plain,mw=keep,keepmw
    print("final twists: local only",sorted(plain),"with MW",sorted(mw))
    assert set(sum(constant.values(),[]))<=mw
```
