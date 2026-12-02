```python
from math import comb, factorial
from functools import cache
from fractions import Fraction
import numpy as np

# Independent rank-six calculation at d=5,k=1. The Boolean flats are
# precisely the old independent transversals. Count them by extending
# a prescribed independent subset of the marked circuit, without using
# Gaussian Mobius inversion. Look for the sharp scale-free discriminant.
@cache
def Q(q,a,b):
    if b<0 or b>a: return 0
    if b==0 or b==a: return 1
    return Q(q,a-1,b-1)+q**b*Q(q,a-1,b)

def L(q,a):
    return sum(q**i for i in range(a))

def prodpoly(u,v):
    w=[0]*(len(u)+len(v)-1)
    for i,x in enumerate(u):
        for j,y in enumerate(v): w[i+j]+=x*y
    return tuple(w)

def geom(s):
    return tuple((-1)**i*comb(s-i,i) for i in range(s//2+1))

@cache
def interval(q,a,aug):
    if not a: return (1,)
    p=[0]*((a-1+aug)//2+1)
    for b in range(a):
        s=(-1)**(a-b+1)*Q(q,a,b)
        for i,c in enumerate(prodpoly(interval(q,b,1),geom(a-b-1+aug))):
            p[i]+=s*c
    return tuple(p)

@cache
def coeffs(q):
    # Dictionary key: (power of m-n, power of n, gate).
    # At dimension one gate=1 requires m>=2; gate=2 requires n>=2.
    T={}
    for a in range(1,6):
        N=[(6,1)] if a==5 else [
            (h,comb(6,h)*sum((-1)**i*comb(6-h,i)*Q(q,5-h-i,a-h-i)
                             for i in range(a-h+1))) for h in range(a+1)]
        assert sum(c for h,c in N)==Q(q,5,a)
        for j in range(a+1):
            gap=a+1-j
            w=prodpoly(prodpoly(interval(1,j,1),geom(gap-1+(a<5))),
                       interval(q,5-a,0))
            for ell in range(j+1):
                e=1
                for i in range(ell,j): e*=L(q,a)-L(q,i)
                assert e%factorial(j-ell)==0
                e//=factorial(j-ell)
                for h,c in N:
                    if ell>h or not c: continue
                    v=T.setdefault((ell,j-ell,(1 if h else 2) if a==1 else 0),[0]*3)
                    u=(-1)**(gap+1)*e*comb(h,ell)*c
                    for i,x in enumerate(w): v[i]+=u*x
    return T

def table(q,ms,ns):
    m=np.array(ms,dtype=object)[:,None]
    n=np.array(ns,dtype=object)[None,:]
    powers=[(m-n)**i for i in range(6)]
    ns_pow=[n**i for i in range(6)]
    Y=np.zeros((len(ms),len(ns),3),dtype=object)
    for (i,j,gate),v in coeffs(q).items():
        z=powers[i]*ns_pow[j]
        if gate: z=z*((m if gate==1 else n)>=2)
        for h,c in enumerate(v): Y[:,:,h]+=c*z
    return Y

assert tuple(table(2,[1],[1])[0,0])==(82304,2176080,3621820)
assert tuple(table(2,[16],[1])[0,0])==(37006154,962650524,1593002002)

weights=list(range(1,81))+[100,128,200,256,512,1024,10000]
best=None
for q in (2,3,4,5,7,8,11,16,31,127):
    Y=table(q,weights,weights)
    for i,m in enumerate(weights):
        for j,n in enumerate(weights):
            A,B,C=Y[i,j]
            v=(Fraction(B*B,A*C),(q,m,n),(A,B,C))
            if best is None or v<best: best=v
s,(qb,mb,nb),g=best
print("minimum sampled B^2/(AC)",best,"D/B^2",1-4/s,flush=True)
print("other d=2,3,4 Newton lower bound 676/43; exceeds this by",
      Fraction(676,43)-s,flush=True)

# Prove or disprove optimality by a piecewise binomial-basis certificate
# for den(s)*B^2-num(s)*A*C. In each chamber total weight degree <=10
# and q degree <=40. Sample one extra layer on each unbounded axis.
def parts(start,tail,degree):
    return [(v,) for v in range(start,tail)]+[tuple(range(tail,tail+degree+2))]

qtail,mtail,ntail=4,max(40,mb+3),8
qparts=parts(2,qtail,40)
mparts=parts(1,mtail,10)
nparts=parts(1,ntail,10)
qs=sum(qparts,())
ms=sum(mparts,())
ns=sum(nparts,())
P=np.empty((len(qs),len(ms),len(ns)),dtype=object)
for i,q in enumerate(qs):
    Y=table(q,ms,ns)
    A,B,C=Y.transpose(2,0,1)
    P[i]=s.denominator*B**2-s.numerator*A*C
for axis,off in ((0,qtail-2),(1,mtail-1),(2,ntail-1)):
    p=np.moveaxis(P,axis,0)[off:]
    for i in range(1,len(p)): p[i:]=p[i:]-p[i-1:-1]
    assert not np.any(p[-1]), ("degree",axis)
P=P[:-1,:-1,:-1]
O=P[:qtail-1,:mtail,:ntail]
bad=np.argwhere(P<0)
print("d=5 global optimality test: negative/zero/positive Newton coefficients",
      len(bad),int(np.sum(P==0)),int(np.sum(P>0)),
      "zero origins",[(i+2,j+1,k+1) for i,j,k in np.argwhere(O==0)][:25],
      "first negative indices and coefficients",
      [(tuple(map(int,idx)),P[tuple(idx)]) for idx in bad[:4]],flush=True)
```
