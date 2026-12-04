```python
from itertools import product
from functools import lru_cache
from math import gcd, comb
import numpy as np
import sympy as sp

def cv(d, L, i):
    return sum((-1)**k*comb(d+1,k)*L(i-k) for k in range(i+1))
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
    es=list(zip(K,K[1:]+K[:1]))
    a=sum(x*v-y*u for (x,y),(u,v) in es)
    b=sum(gcd(x-u,y-v) for (x,y),(u,v) in es)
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
    def e(k): return (1,H-1)[k] if k<2 else 0
    return times(e,[1,2,3,2,1],i),times(e,[1,0,1,0,1],i)
def coarse(E,H,s,i):
    X=prism(lambda m:hexL(s*m),H,[1,1,1],i)
    S=prism(lambda m:hexL(s*m),H,[1,2,1],i)
    B,U=axial(H,i)
    return E-2*X-3*S-2*B-6*U
def hexcone(c,k,H,i):
    return (cv(4,lambda m:hexL(c*m)**2,i)
            +(H-1)*cv(4,lambda m:hexL(c*m+k)**2,i-1))

# Use an inscribed hexagon with c=floor(2*r/5), rather than floor(r/3).
# Its circumradius c is <= the triangle inradius sqrt(norm(w))/2,
# since norm(w)>=3*r^2/4. The containing hexagon can be taken to
# have integral radius <= (5*c+4)/2. Prism numerator monotonicity
# in *real* radius above 1 is verified symbolically below.
x,y,v,c,k,s=sp.symbols('x y v c k s')
U=sp.Rational(5,2)*c+2
mixed_polys=[]
pure_polys=[]
for i in (2,3,4):
    penalty=-coarse(0,y+2,s,i)
    assert min(sp.Poly(sp.diff(penalty,s).subs(s,1+x),x,y).coeffs())>=0
    P=sp.Poly(coarse(hexcone(c,k,y+2,i),y+2,U,i),k)
    mixed_polys.append(sp.Poly(sum(a*(c*v)**j[0]*(1+v)**(4-j[0])
                                   for j,a in P.terms()),c,v,y))
    pure_polys.append(sp.Poly(coarse(pure(c,2+y,i),2+y,2*c,i),c,y))

def cutoff(polys):
    for cut in range(1,101):
        cert=[]
        for p in polys:
            q=sp.Poly(p.as_expr().subs(c,cut+x),x,*p.gens[1:])
            cert.append((q.TC(),min(q.coeffs())))
            if cert[-1][1]<0: break
        if len(cert)==3 and min(b for a,b in cert)>=0: return cut,cert
    raise ArithmeticError("no positivity certificate through 100")
C0,cert=cutoff(mixed_polys)
N0,cert0=cutoff(pure_polys)
print("mixed r>=2n, floor(2r/5)>=",C0,cert,
      "\npure r<=2n, n>=",N0,cert0,flush=True)

@lru_cache(None)
def cone_data(w):
    T=hull(orb(w)); F=[]
    for (a,b),(c,e) in zip(T,T[1:]+T[:1]):
        g=gcd(c-a,e-b)
        F.append(((e-b)//g,(a-c)//g))
    ds={max(l*a+k*b for a,b in T) for l,k in F}
    assert len(ds)==1
    d=ds.pop()
    lo=np.min(T,axis=0)*5; hi=np.max(T,axis=0)*5
    x=np.arange(lo[0],hi[0]+1,dtype=np.int64)[:,None]
    y=np.arange(lo[1],hi[1]+1,dtype=np.int64)[None,:]
    j=np.maximum.reduce([a*x+b*y for a,b in F])
    hist=np.bincount(j[j<5*d],minlength=5*d).cumsum().reshape(5,d)
    assert all(int(hist[m,0])==pick(T)(m) for m in range(5))
    # For each of the H-1 shifted summands use its least possible
    # numerator coefficient, including the zero shift for an interior j.
    h=hist**2
    return {i:(int(cv(4,lambda m:h[m,0],i)),
               int(cv(4,lambda m:h[m],i-1).min())) for i in (2,3,4)}

def upper(n,w):
    tri=orb(w)
    X=pick(hull(orb((2*n,0))+orb((n+1,n))+tri))
    S=pick(hull(orb((n,0))+orb(((n+2)//2,(n+1)//2))+tri))
    A=pick(hull(orb((2*n,0))))
    return lambda H,i:(prism(X,H,[1,1,1],i),prism(S,H,[1,2,1],i),
                       prism(A,H,[1,1,1],i))
def gaps(E,H,up,i):
    X,S,x=up; B,U=axial(H,i)
    return (E-2*X+B-3*(S-U),E-2*X+B-3*U,
            E+4*x+4*B-3*S-6*U,E+x-2*B)
def failures(n,w):
    out=[]
    up=upper(n,w)
    for i in (2,3,4):
        a,b=[gaps(pure(n,H,i),H,up(H,i),i) for H in (2,3)]
        for t in range(4):
            def intersect(lo,hi,value,slope):
                if slope>0:
                    h=2+(-value-1)//slope
                    hi=h if hi is None else min(hi,h)
                elif slope<0: lo=max(lo,2+value//(-slope)+1)
                elif value>=0: hi=1
                return lo,hi
            lo,hi=intersect(2,None,a[t],b[t]-a[t])
            if hi is not None and hi<lo: continue
            if rad(w):
                base,step=cone_data(w)[i]
                z=[gaps(base+(H-1)*step,H,up(H,i),i)[t] for H in (2,3)]
                lo,hi=intersect(lo,hi,z[0],z[1]-z[0])
            if hi is None or lo<=hi: out.append((i,t,lo,hi))
    return out

R=(5*C0-1)//2
rmax=max(R,2*(N0-1))
W=sorted({min(orb(w)) for w in product(range(-rmax,rmax+1),repeat=2) if rad(w)<=rmax},
         key=lambda w:(norm(w),w))
for n in range(1,max(N0-1,R//2)+1):
    finite=[w for w in W if not (rad(w)<=2*n and n>=N0)
            and not (rad(w)>=2*n and 2*rad(w)//5>=C0)]
    left=[(w,b) for w in finite if (b:=failures(n,w))]
    print("n",n,"residual orbits tested",len(finite),"inconclusive",len(left),
          [(w,sorted({t[0] for t in b})) for w,b in left],flush=True)
    if left: print("first remaining height constraints",left[:6],flush=True)
```
