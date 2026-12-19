```python
from itertools import combinations, product
from math import gcd, prod
from functools import lru_cache
from sympy import factorint, primerange

@lru_cache(None)
def fac(n):
    return {int(p):int(e) for p,e in factorint(abs(n)).items()}

def sf(n):
    return (1 if n>0 else -1)*prod(p for p,e in fac(n).items() if e%2)

def tidy(A,B):
    assert B and A*A!=4*B
    h=prod(p**min(e//4,fac(A).get(p,0)//2 if A else e//4)
           for p,e in fac(B).items())
    return A//h**2,B//h**4,h

def loc(d,A,B,p):
    c=B//d
    if not p:
        return d>0 or c>0 or (A>0 and A*A>4*B)
    def softsquare(n):
        if not n:
            return True
        v=0
        while n%p==0:
            n//=p
            v+=1
        return not v%2 and (n%8==1 if p==2 else pow(n%p,(p-1)//2,p)==1)
    def chart(a,c,start,step):
        todo=[(x,step) for x in start]
        while todo:
            x,m=todo.pop()
            n=(a*x*x+A)*x*x+c
            if softsquare(n):
                return True
            if n%(m if p!=2 else max(1,m//4)) != 0:
                continue
            if m>=p**(12 if p==2 else 7):
                return True  # unresolved disk: retain, never use as an obstruction
            todo.extend((x+m*j,m*p) for j in range(p))
        return False
    return chart(d,c,range(p),p) or chart(c,d,[0],p)

def alpha(A,B):
    div=[1]
    for p in fac(B):
        div += [p*x for x in div]
    places=[0]+sorted({2}|set(fac(B))|set(fac(A*A-4*B)))
    return sorted(d for a in div for d in (a,-a) if all(loc(d,A,B,p) for p in places))

@lru_cache(None)
def cert(A,B):
    a=alpha(A,B)
    A2,B2,_=tidy(-2*A,A*A-4*B)
    b=alpha(A2,B2)
    ub=(len(a)*len(b)).bit_length()-1-2
    assert ub>=0
    if ub:
        return (ub,)
    tors=0
    counts=[]
    for p in primerange(5,150):
        if B*(A*A-4*B)%p==0:
            continue
        F=[(x*((x+A)*x+B))%p for x in range(p)]
        ct=p+1+sum((1 if pow(f,(p-1)//2,p)==1 else -1) for f in F if f)
        if gcd(tors,ct)!=tors:
            tors=gcd(tors,ct)
            counts.append((p,ct))
    return ub,a,b,tors,counts

L=[(-1,5),(1,5),(7,-1),(7,1)]
for T in [(1,6,6,2),(3,2,2,6)]:
    print("twist",T)
    hist={}
    for i,j in combinations(range(4),2):
        ai,bi=L[i]
        aj,bj=L[j]
        for A0,B0 in [(-1,17),(17,-1)]:
            # s=L_i/L_j, inverse homogeneous coordinates
            # (u:v)=(bi-bj*s:aj*s-ai).
            q2=A0*bj*bj+B0*aj*aj
            q1=-2*(A0*bi*bj+B0*ai*aj)
            q0=A0*bi*bi+B0*ai*ai
            D=sf(T[i]*T[j])
            A,B,h=tidy(D*q1,D*D*q2*q0)
            ans=cert(A,B)
            hist[ans[0]]=hist.get(ans[0],0)+1
            if ans[0]==0:
                print("  rank zero: lines",i+1,j+1,"quadratic",(A0,B0),
                      "E(A,B)",(A,B),"x=(D*q2/h^2)*s",(D*q2,h*h),
                      "alpha,dual,torsion bound,good counts",ans[1:])
    print("  rank upper bound histogram",hist)
```
