```python
from itertools import combinations
from functools import lru_cache
from math import gcd, isqrt
from random import Random
from collections import Counter
import sympy as sp

# Try to resolve the high-coverage five-pattern with four unresolved
# twists. Three of its four quadratic factors give a genus-two quotient
# on each twist. Use rational Richelot isogenies in BOTH directions to
# bound its rank. Local sampling gives lower bounds only; a local image
# is used as an upper bound ONLY when the two lower bounds saturate the
# exact local isogeny index product.
S=(0,1,4,12,13)
forms=((1,2,-11),(9,-6,-11),(3,-30,11),(3,-18,11))
branches=((1,3),(22,-33),(-2,-1),(-11,11))
@lru_cache(None)
def primes(n): return tuple(map(int,sp.factorint(abs(n))))
@lru_cache(None)
def sf(n):
    k=-1 if n<0 else 1
    for p,e in sp.factorint(abs(n)).items():
        if e%2:k*=int(p)
    return k
def scale(k,F):return tuple(k*x for x in F)
def bracket(P,Q):
    a,b,c=P;d,e,f=Q
    return (a*e-b*d,2*(a*f-c*d),b*f-c*e)
def res(P,Q):
    a,b,c=P;d,e,f=Q
    return (a*f-c*d)**2-(a*e-b*d)*(b*f-c*e)
def primitive(F):
    g=gcd(*F)
    return g,tuple(x//g for x in F)
def model(F,k=1):
    out=[]
    for f in F:
        g,h=primitive(f);k*=g;out.append(h)
    out[0]=scale(sf(k),out[0])
    return tuple(out)
def dual(F):
    # Ascending coefficient determinant and G'_{i+1}G_{i+2}-G_{i+1}G'_{i+2}.
    a,b,c=F
    delta=-int(sp.Matrix(F).det())
    if not delta:return None
    return model((bracket(b,c),bracket(c,a),bracket(a,b)),delta)
def span_add(B,x):
    while x:
        j=x.bit_length()-1
        if j not in B:B[j]=x;return True
        x^=B[j]
    return False
def inspan(B,x):
    while x:
        j=x.bit_length()-1
        if j not in B:return False
        x^=B[j]
    return True
def vp(x,p):
    if not x:return 10000
    if p==2:return (x&-x).bit_length()-1
    n=0
    while x%p==0:x//=p;n+=1
    return n
def dim(p):return 1 if not p else 3 if p==2 else 2
def sqcl(x,p):
    assert x
    if not p:return int(x<0)
    v=vp(x,p);u=x//p**v
    if p==2:
        # Representatives (-1,5,2); bits for units 1,3,5,7 -> 0,3,2,1.
        return (0,3,2,1)[(u%8)//2] | ((v&1)<<2)
    return int(pow(u%p,(p-1)//2,p)!=1) | ((v&1)<<1)
@lru_cache(None)
def rootunit(a,p):
    if p==2:
        return next(v for v in range(1,32,2) if v*v%32==a)
    return int(sp.sqrt_mod(a,p))
def extsquare(a,b,d,p):
    # a+b*sqrt(d). Its square root exists iff its norm is a square and
    # one of 2*(a +/- sqrt(norm)) is a square. Their product is 4*d*b^2.
    if not b:
        return bool(a) and sqcl(a,p) in (0,sqcl(d,p))
    n=a*a-d*b*b
    if not n or sqcl(n,p):return False
    w=vp(n,p)//2
    prec=32 if p==2 else p
    r=p**w*rootunit((n//p**(2*w))%prec,p)
    z=a+r if vp(a+r,p)<=vp(a-r,p) else a-r
    return sqcl(2*z,p) in (0,sqcl(d,p))
def eval1(F,u,v):
    return [a*u*u+b*u*v+c*v*v for a,b,c in F]
def eval2(F,u,w,v,d):
    return [(a*(u*u+d*w*w)+b*u*v+c*v*v,w*(2*a*u+b*v)) for a,b,c in F]
def degree2(F,u,w,v,d,p):
    g=eval2(F,u,w,v,d)
    A,B=1,0
    for a,b in g:A,B=A*a+d*B*b,A*b+B*a
    if not extsquare(A,B,d,p):return None
    n,m=[a*a-d*b*b for a,b in g[:2]]
    return sqcl(n,p)|(sqcl(m,p)<<dim(p))
def rational(F,u,v,p):
    a,b,c=eval1(F,u,v)
    if a*b*c and not sqcl(a*b*c,p):
        return sqcl(a,p)|(sqcl(b,p)<<dim(p))
    return None

def local(F,H,p):
    R=Random(17041+p)
    bases=[{},{}]; first=[None,None]
    target=2 if not p else 6 if p==2 else 4
    def enough():return sum(map(len,bases))==target
    def points(u,v):
        for j,G in enumerate((F,H)):
            x=rational(G,u,v,p)
            if x is None:continue
            if first[j] is None:first[j]=x
            span_add(bases[j],x^first[j])
    # Integer roots of some factors may be close to one another p-adically;
    # small rational numbers as well as both projective charts are sampled.
    for h in range(1,19):
        for v in range(1,h+1):
            if gcd(h,v)!=1:continue
            for u,w in ((h,v),(-h,v),(v,h),(-v,h)):points(u,w)
        if enough():return bases,True
    if not p:
        return bases,enough()
    if p==2:
        exts=(-1,5,-5,2,-2,10,-10)
    else:
        z=next(i for i in range(2,p) if pow(i,(p-1)//2,p)!=1)
        exts=(z,p,z*p)
    for k in range(4500):
        d=exts[k%len(exts)]
        u=R.randrange(-2*p**3,2*p**3+1)
        w=R.randrange(1,p*p+2)*p**R.randrange(3)
        v=p**R.randrange(3)
        if not (u%p or w%p or v%p):continue
        for j,G in enumerate((F,H)):
            x=degree2(G,u,w,v,d,p)
            if x is not None:span_add(bases[j],x)
        if enough():return bases,True
        if not k%7:
            points(u,v)
            if enough():return bases,True
    assert sum(map(len,bases))<=target
    return bases,False

def support(F):
    # A common prime in primitive binary values divides the homogeneous
    # resultant. Away from the two resultants of G_i, its valuation must
    # be even at any non-branch point because the product is a square.
    return [set(primes(res(F[i],F[(i+1)%3])*res(F[i],F[(i+2)%3]))) for i in range(3)]
def ds(P):
    a=[1,-1]
    for p in sorted(P):a += [p*v for v in a]
    return a
def possibilities(F):
    P,Q,R=support(F)
    return [(d,e) for d in ds(P) for e in ds(Q) if set(primes(sf(d*e)))<=R]
def bound(F):
    H=dual(F)
    if H is None:return "singular Richelot kernel",None
    G=(F,H)
    val=[possibilities(x) for x in G]
    ps={0,2}
    for x in G:
        for t in support(x):ps.update(t)
    info=[]
    for p in sorted(ps):
        bases,exact=local(F,H,p)
        info.append((p,tuple(len(B) for B in bases),exact))
        if not exact:continue
        for j in (0,1):
            val[j]=[(d,e) for d,e in val[j] if inspan(bases[j],sqcl(d,p)|(sqcl(e,p)<<dim(p)))]
    sizes=tuple(map(len,val))
    assert all(n and not n&(n-1) for n in sizes)
    # #coker(phi)*#coker(dual phi)=2^(rank+4) globally.
    ub=sum(n.bit_length()-1 for n in sizes)-4
    assert ub>=0,(F,H,val,info)
    return ub,(sizes,info,val)
stats=Counter()
for D,E in branches:
    best=None
    for ids in combinations(range(4),3):
        ks=(D,D,E,E)
        F=model([forms[i] for i in ids],ks[ids[0]]*ks[ids[1]]*ks[ids[2]])
        ub,data=bound(F)
        if data is None:
            print("branch",D,E,"forms",ids,ub,flush=True);continue
        sizes,info,val=data
        stats[ub]+=1
        print("branch",D,E,"forms",ids,"rank <=",ub,"image-size bounds",sizes,
              "local (place,(dimensions),saturated)",info,flush=True)
        if best is None or ub<best[0]:best=(ub,ids,F,dual(F),val)
    print("BEST",D,E,best,flush=True)
print("Pattern",S,"rank-bound histogram",sorted(stats.items()))
```
