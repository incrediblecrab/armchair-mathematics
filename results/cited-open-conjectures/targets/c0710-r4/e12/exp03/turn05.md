```python
from fractions import Fraction as F
from itertools import product, combinations
from functools import reduce
from math import gcd, isqrt
from sympy import factorint, primerange

shapes=[(1,4),(1,25),(1,9),(4,25),(1,16),(1,49),(9,49),(9,16),
        (4,9),(1,36),(9,25),(1,81),(8,9),(3,49),(1,3)]

def insert(B,w):
    while w:
        k=w.bit_length()-1
        if k not in B:
            B[k]=w
            return True
        w ^= B[k]
    return False

def loc(n,p):
    if p==0:
        return int(n<0)
    v=0
    while n%p==0:
        n//=p
        v+=1
    if p==2:
        return (v%2) | (2*int(n%4==3)) | (4*int(n%8 in (3,5)))
    return (v%2) | (2*int(pow(n%p,(p-1)//2,p)!=1))

def factors(x,roots):
    f=[x-r for r in roots]
    if 0 in f:
        k=f.index(0)
        f[k]=f[(k+1)%3]*f[(k+2)%3]
    return f

def local_image(roots,p):
    dim=1 if p==0 else 3 if p==2 else 2
    width=dim
    B={}
    witnesses=[]
    def use(x,den=1):
        # x/den with positive square denominator
        f=factors(x,[r*den for r in roots])
        a,b,c=(loc(n,p) for n in f)
        if a^b^c==0 and insert(B,a|(b<<width)):
            witnesses.append((x,den,a|(b<<width)))
    for r in roots:
        use(r)
    if p:
        for v in range(0,32):
            if len(B)==dim:
                break
            for r in roots:
                for h in range(1,min(2*p+8,160)):
                    if h%p:
                        for sign in (-1,1):
                            use(r+sign*h*p**v)
                if len(B)==dim:
                    break
            if p==2 and v==0:
                for j in range(1,64,2):
                    use(j,4)
    assert len(B)==dim,(roots,p,B)
    return width,B,witnesses

def descent(e,f):
    roots=(0,-e*e,-f*f)
    ps=[0,*sorted(factorint(2*e*f*(f*f-e*e)))]
    gens=[-1,*ps[1:]]
    eq={}
    trace=[]
    local=[]
    for p in ps:
        width,B,W=local_image(roots,p)
        local.append(W)
        cols=[loc(n,p)<<shift for shift in (0,width) for n in gens]
        for h in range(1,1<<(2*width)):
            if all((h&b).bit_count()%2==0 for b in B.values()):
                insert(eq,sum(((h&b).bit_count()%2)<<j for j,b in enumerate(cols)))
        trace.append(len(eq))
    return 2*len(gens)-len(eq),ps,trace,local

def sqr(z):
    if z<0:
        return None
    a=isqrt(z.numerator)
    b=isqrt(z.denominator)
    return F(a,b) if a*a==z.numerator and b*b==z.denominator else None

def analyze(e,f):
    g=e+f
    dim,ps,tr,W=descent(e,f)
    print("S", (0,e,f,g),"2-Selmer dimension",dim,"places",ps,"constraint ranks",tr)
    if dim!=2:
        return
    roots=(0,-e*e,-f*f)
    D=(F(e*f),F(e*f*g))
    def add(P,Q):
        if P is None or Q is None:
            return Q if P is None else P
        x,y=P; z,w=Q
        if x==z and y==-w:
            return None
        m=(w-y)/(z-x) if x!=z else (3*x*x+2*(e*e+f*f)*x+e*e*f*f)/(2*y)
        u=m*m-e*e-f*f-x-z
        return u,-y+m*(x-u)
    tors={None,*[(F(r),F(0)) for r in roots]}
    tors |= {add(P,D) for P in list(tors)}
    assert len(tors)==8
    for x,y in [T for T in tors if T is not None and T[1]!=0]:
        rs=[sqr(x-r) for r in roots]
        if None in rs:
            continue
        for a,b,c in product(*[(t,-t) for t in rs]):
            if a*b*c!=-y:
                continue
            u=x+a*b+a*c+b*c
            H=(u,-y-(a+b+c)*(u-x))
            assert add(H,H)==(x,y)
            tors |= {add(H,T) for T in list(tors)}
            break
        if len(tors)==16:
            break
    # Independent torsion bound via multiple good primes.
    orders=[]
    for p in primerange(5,150):
        if p in ps:
            continue
        qr={i*i%p for i in range(1,p)}
        a=[(t*(t+e*e)*(t+f*f))%p for t in range(p)]
        orders.append(1+sum(1 if z==0 else 2 if z in qr else 0 for z in a))
    assert reduce(gcd,orders)==len(tors),(e,f,orders,tors)
    # From t=p/q on the quartic to X=ef+efg/t on the shifted cubic.
    ts={F(0)}|{F(e*f*g,T[0]-e*f) for T in tors if T is not None and T[0]!=e*f}
    good=[]
    for t in sorted(ts):
        vals=[t+i for i in (0,e,f,g)]
        v=next(h for h in vals if h)
        if all(sqr(h*v) is not None for h in vals):
            good.append(str(t))
    print("  torsion size",len(tors),"all finite quartic t",list(map(str,sorted(ts))),
          "nonconstant square-progression ratios",good)
    if not good:
        print("  local witness lists (x numerator, square denominator, packed class):",W)
for e,f in shapes:
    analyze(e,f)
```
