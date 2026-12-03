```python
from itertools import combinations, product
from math import gcd, isqrt
from collections import Counter
from functools import lru_cache

targets = [
    (0,1,2,11,12), (0,1,6,12,14), (0,1,12,13,17),
    (0,1,7,13,15), (0,2,9,11,17), (0,3,4,8,14),
    (0,3,5,14,17), (0,4,5,11,17),
    (0,1,2,5,7), (0,3,5,6,10)
]

def sqpart(n):
    k=1
    for p in range(2,isqrt(abs(n))+1):
        while n%(p*p)==0:
            n//=p*p
            k*=p
    return n,k

def options(I):
    for J in combinations(I,3):
        a,b,c=J
        g,h=b-a,c-b
        XY=sorted(set(I)-set(J))
        choices=[]
        for x in XY:
            k=x-c
            choices.append([sqpart(v) for v in
                            [k*(k+h),(k+h)*(k+g+h),k*(k+g+h)]])
        for i,j in product(range(3),repeat=2):
            D1,v1=choices[0][i]; D2,v2=choices[1][j]
            if D1!=1 and D2!=1 and D1!=D2: continue
            D=D2 if D1==1 else D1
            cases=[]
            for e,f in product((1,-1),repeat=2):
                conj=(e if D1==1 else -e, f if D2==1 else -f)
                if (e,f)<conj: continue
                qs=[]
                for x,s,dd,ss,idx in zip(XY,(v1,v2),(D1,D2),(e,f),(i,j)):
                    k=x-c
                    z=(s*ss,0) if dd==1 else (0,s*ss)
                    if idx==0:
                        qs.append(((2*(k+z[0]),2*z[1]),
                                   (-(g+h)*(2*k+h+2*z[0]),-2*(g+h)*z[1])))
                    elif idx==1:
                        qs.append(((2*(k+z[0]),2*z[1]),((g+h)*h,0)))
                    else:
                        qs.append(((2*(k-z[0]),-2*z[1]),
                                   (h*(-g-h-2*k+2*z[0]),2*h*z[1])))
                cases.append((e,f,*qs))
            yield J,(i+1,j+1),D,cases

def add(A,B):return A[0]+B[0],A[1]+B[1]
def sub(A,B):return A[0]-B[0],A[1]-B[1]
def sc(A,n):return A[0]*n,A[1]*n
def mul(A,B,D):return A[0]*B[0]+D*A[1]*B[1],A[0]*B[1]+A[1]*B[0]

def root(A,D):
    a,b=A
    if b==0:
        if a>=0 and (t:=isqrt(a))**2==a:return t,0
        if D!=1 and a%D==0 and a//D>=0 and (t:=isqrt(a//D))**2==a//D:return 0,t
        return
    n=a*a-D*b*b
    if n<0 or (w:=isqrt(n))**2!=n:return
    for v in (a+w,a-w):
        if v>0 and v%2==0 and (t:=isqrt(v//2))**2==v//2 and b%(2*t)==0:
            return t,b//(2*t)

primes=[p for p in range(5,350) if all(p%d for d in range(2,isqrt(p)+1))]
qr={p:[0 if i==0 else 1 if pow(i,(p-1)//2,p)==1 else -1 for i in range(p)] for p in primes}
@lru_cache(None)
def embeds(D,p):
    return [0] if D==1 else [s for s in range(p) if s*s%p==D%p and s!=0]

def rank_witness(D,abc,points):
    goal=1 if D==1 else 2
    bases={l:[] for l in (3,5,7)}
    nt=set()
    for p in primes:
        for s in embeds(D,p):
            def red(x):return (x[0]+s*x[1])%p
            a,b,c=[red(x) for x in abc]
            if (a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c)%p==0:continue
            n=p+1+sum(qr[p][(((x+a)*x+b)*x+c)%p] for x in range(p))
            def plus(P,Q):
                if P is None:return Q
                if Q is None:return P
                x,y=P; z,w=Q
                if x==z:
                    if (y+w)%p==0:return
                    t=(3*x*x+2*a*x+b)*pow(2*y,-1,p)%p
                else:t=(w-y)*pow(z-x,-1,p)%p
                u=(t*t-a-x-z)%p
                return u,(t*(x-u)-y)%p
            def times(m,P):
                T=None
                while m:
                    if m%2:T=plus(T,P)
                    m//=2
                    if m:P=plus(P,P)
                return T
            for l in bases:
                if n%l or p==l:
                    if n%l and p!=l:nt.add(l)
                    continue
                if len(bases[l])==goal:continue
                V=[]
                for X,Y,H in points:
                    if H%p==0:break
                    u=pow(H,-1,p)
                    P=(red(X)*u*u%p,red(Y)*u**3%p)
                    assert (P[1]**2-(((P[0]+a)*P[0]+b)*P[0]+c))%p==0
                    V.append(times(n//l,P))
                if len(V)!=len(points):continue
                R=next((v for v in V if v is not None),None)
                if R is None:continue
                tab={times(j,R):j for j in range(l)}
                row=[tab[v] for v in V]
                for pivot,old,_,_ in bases[l]:
                    v=row[pivot]
                    row=[(x-v*y)%l for x,y in zip(row,old)]
                if any(row):
                    pivot=next(i for i,v in enumerate(row) if v)
                    v=pow(row[pivot],-1,l)
                    bases[l].append((pivot,[x*v%l for x in row],p,s))
            for l in nt:
                if len(bases[l])>=goal:return l,[(p,s) for _,_,p,s in bases[l]]
    return None

@lru_cache(None)
def check(D,L,M,L2,M2):
    def m(x,y):return mul(x,y,D)
    b=add(L,L2); c=add(add(M,M2),m(L,L2))
    d=add(m(L,M2),m(L2,M)); e=m(M,M2)
    b2=(b[0]//2,b[1]//2)
    u0=sub(m(b2,b2),c)
    abc=(c,sub(m(b,d),sc(e,4)), add(m(d,d),sc(m(u0,e),4)))
    pts={(u0,add(m(b2,u0),d),1)}
    for H,Tmax,Vmax in ((1,60,8),(2,40,4),(3,35,3),(4,30,2)):
        for t in range(-Tmax,Tmax+1):
            for v in (range(-Vmax,Vmax+1) if D!=1 else (0,)):
                if gcd(t,v,H)!=1:continue
                T=(t,v);TT=m(T,T)
                F=add(add(TT,sc(m(L,T),H)),sc(M,H*H))
                G=add(add(TT,sc(m(L2,T),H)),sc(M2,H*H))
                Y=root(m(F,G),D)
                if Y is None:continue
                U=add(sc(add(Y,TT),2),sc(m(b,T),H))
                V=add(sc(m(sub(U,sc(u0,H*H)),T),2),
                      sc(add(m(b2,U),sc(d,H*H)),H))
                pts.add((U,V,H))
    pts=sorted(pts)
    return rank_witness(D,abc,pts),len(pts)

for I in targets:
    opts=list(options(I)); proved=0; remaining=[]
    for J,ij,D,cases in opts:
        failures=[]
        for e,f,(L,M),(L2,M2) in cases:
            cert,n=check(D,L,M,L2,M2)
            if cert is None:failures.append((e,f,n))
        if not failures:proved+=1
        else:remaining.append((J,ij,D,failures))
    print("PATTERN",I,"options",len(opts),"blocked by certified rank at delta=1",proved,
          "unblocked",len(remaining),flush=True)
    for x in remaining[:10]:print("   ",x,flush=True)
```
