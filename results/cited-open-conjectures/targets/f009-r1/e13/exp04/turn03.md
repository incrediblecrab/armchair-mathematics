```python
from itertools import product
from math import comb, gcd
from functools import lru_cache
import sympy as sp

def cv(d,f,i):
    return sum((-1)**k*comb(d+1,k)*f(i-k) for k in range(i+1))
def times(f,p,i):
    return sum(a*f(i-k) for k,a in enumerate(p[:i+1]))
def orb(w):
    a,b=w
    return ((a,b),(-b,a-b),(b-a,-a))
def rad(w): return max(abs(w[0]),abs(w[1]),abs(w[0]-w[1]))
def norm(w): return w[0]**2-w[0]*w[1]+w[1]**2
def cross(o,p,q):
    return (p[0]-o[0])*(q[1]-o[1])-(p[1]-o[1])*(q[0]-o[0])
def hull(v):
    v=sorted(set(v))
    def chain(v):
        s=[]
        for p in v:
            while len(s)>1 and cross(s[-2],s[-1],p)<=0: s.pop()
            s.append(p)
        return s
    return chain(v)[:-1]+chain(v[::-1])[:-1]
def pick(K):
    edges=list(zip(K,K[1:]+K[:1]))
    a=sum(x*v-y*u for (x,y),(u,v) in edges)
    b=sum(gcd(x-u,y-v) for (x,y),(u,v) in edges)
    return lambda m:(a*m*m+b*m)//2+1
def pureL(n,m):
    def b4(k): return (k+1)*(k+2)*(k+3)*(k+4)
    num=sum(a*b4(2*n*m-k) for k,a in enumerate((1,2,3,2,1)))
    return num//24 if isinstance(num,int) else num/24
def pure(n,H,i):
    return cv(5,lambda m:(1+H*m)*pureL(n,m),i)
def prism(L,H,p,i):
    return times(lambda k:cv(3,lambda m:(1+H*m)*L(m),k),p,i)
def hexL(k): return 1+3*k*(k+1)
def axial(H,i):
    def e(k): return [1,H-1][k] if k<2 else 0
    return times(e,[1,2,3,2,1],i),times(e,[1,0,1,0,1],i)

# A single sufficient inequality for all irreducibles, using nonnegative
# individual traces X,B,S,U. The diagonal slice numerator is nonnegative
# and monotone up to its lattice prism enclosure by the pulling argument.
def coarse(E,H,s,i):
    X=prism(lambda m:hexL(s*m),H,[1,1,1],i)
    S=prism(lambda m:hexL(s*m),H,[1,2,1],i)
    B,U=axial(H,i)
    return E-2*X-3*S-2*B-6*U

# K=(c*hexagon)^2 in the mixed layer, with c=floor(rad(w)/3).
# This containment follows from Euclidean geometry in a triangular
# lattice: circumradius(w) >= sqrt(3)*rad(w)/2; inradius is half that;
# the unit hexagon has circumradius 1.
# For the double pyramid from K to the two endpoint origins, group each
# horizontal lattice layer by its offset from an integral multiple of K.
# Removing one offset-zero summand leaves h*(K) plus H-1 shifted
# numerators. This lower bound does not depend on the mixed height j.
def hexcone(c,k,H,i):
    L=lambda m:hexL(c*m)**2
    return cv(4,L,i)+(H-1)*cv(4,lambda m:hexL(c*m+k)**2,i-1)

x,y,v=sp.symbols('x y v', nonnegative=True)
C0=None
for cutoff in (2,3,4,5,6,7,8,10):
    c=sp.Symbol("c")
    # Substitute k/c=v/(1+v); clear denominator before shifting c.
    cert=[]
    for i in (2,3,4):
        k=sp.Symbol("k")
        p=sp.Poly(coarse(hexcone(c,k,y+2,i),y+2,3*c+2,i),k)
        f=sum(a*(c*v)**j[0]*(1+v)**(4-j[0]) for j,a in p.terms())
        P=sp.Poly(f.subs(c,cutoff+x),x,y,v)
        cert.append((P.TC(),min(P.coeffs())))
    if min(b for a,b in cert)>=0:
        C0=cutoff
        print("all r>=2n with floor(r/3)>=",C0,
              "coarse gaps after denominator clearing (constant,min coeff)",cert,flush=True)
        break
assert C0 is not None
N0=None
for cutoff in (1,2,3,4,5,6,8):
    n=cutoff+x
    cert=[]
    for i in (2,3,4):
        P=sp.Poly(coarse(pure(n,2+y,i),2+y,2*n,i),x,y)
        cert.append((P.TC(),min(P.coeffs())))
    if min(b for a,b in cert)>=0:
        N0=cutoff
        print("all r<=2n with n>=",N0,"coarse gaps (constant,min coeff)",cert,flush=True)
        break
assert N0 is not None

# For the remaining finite set of (n,w), use the actual triangle K_w
# instead of the inscribed hexagon. The triangle's primitive facet
# constants all equal d. Get the exact shifted counts for every k/d by
# distributing planar points into bins of their largest facet value.
@lru_cache(None)
def cone_data(w):
    T=hull(orb(w)); F=[]
    for (a,b),(c,e) in zip(T,T[1:]+T[:1]):
        g=gcd(c-a,e-b)
        F.append(((e-b)//g,(a-c)//g))
    ds={max(l*a+k*b for a,b in T) for l,k in F}
    assert len(ds)==1
    d=ds.pop()
    hist=[0]*(5*d)
    for a,b in product(range(5*min(p[0] for p in T),5*max(p[0] for p in T)+1),
                       range(5*min(p[1] for p in T),5*max(p[1] for p in T)+1)):
        j=max(l*a+k*b for l,k in F)
        if j<5*d: hist[j]+=1
    for j in range(1,len(hist)): hist[j]+=hist[j-1]
    result={}
    for i in (2,3,4):
        base=cv(4,lambda m:hist[m*d]**2,i)
        step=min(cv(4,lambda m:hist[m*d+k]**2,i-1) for k in range(d))
        result[i]=base,step
    return result

def upper(n,w,H,i):
    tri=orb(w)
    X=pick(hull(orb((2*n,0))+orb((n+1,n))+tri))
    S=pick(hull(orb((n,0))+orb(((n+2)//2,(n+1)//2))+tri))
    base=pick(hull(orb((2*n,0))))
    return (prism(X,H,[1,1,1],i),prism(S,H,[1,2,1],i),
            prism(base,H,[1,1,1],i))
def gaps(E,H,upper,i):
    X,S,x=upper
    B,U=axial(H,i)
    return (E-2*X+B-3*(S-U),E-2*X+B-3*U,
            E+4*x+4*B-3*S-6*U,E+x-2*B)

def misses(n,w,i):
    def vals(H):
        u=upper(n,w,H,i)
        bounds=[pure(n,H,i)]
        if rad(w):
            a,b=cone_data(w)[i]
            bounds += [a+(H-1)*b]
        return [gaps(E,H,u,i) for E in bounds]
    a,b=vals(2),vals(3)
    bad=[]
    for t in range(4):
        lo,hi=2,None
        for A,B in zip(a,b):
            value=A[t]; slope=B[t]-value
            if slope>0:
                h=2+(-value-1)//slope
                hi=h if hi is None else min(hi,h)
            elif slope<0: lo=max(lo,2+value//(-slope)+1)
            elif value>=0: hi=1
        if hi is None or lo<=hi: bad.append((i,t,lo,hi))
    return bad

rmax=max(3*C0-1,2*(N0-1))
W=sorted({min(orb(w)) for w in product(range(-rmax,rmax+1),repeat=2) if rad(w)<=rmax},
         key=lambda w:(norm(w),w))
nmax=max(N0-1,(3*C0-1)//2)
for n in range(1,nmax+1):
    finite=[w for w in W if not (rad(w)<=2*n and n>=N0)
            and not (rad(w)>=2*n and rad(w)//3>=C0)]
    left=[(w,b) for w in finite if (b:=sum((misses(n,w,i) for i in (2,3,4)),[]))]
    print("n",n,"residual orbits tested",len(finite),"inconclusive",len(left),
          [(w,sorted({t[0] for t in b})) for w,b in left],flush=True)
    if left: print("first remaining height constraints",left[:3],flush=True)
```
