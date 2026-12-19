```python
from fractions import Fraction as F
from functools import total_ordering
from itertools import combinations, permutations, product
from collections import Counter
from math import gcd, isqrt, sqrt
from sympy import factorint

# Sparse multiquadratic arithmetic. Each key d is squarefree; its coefficient
# multiplies the positive sqrt(d). Equality is coefficientwise, not syntactic.
@total_ordering
class M:
    def __init__(self, x=0):
        self.v = (x.v if isinstance(x,M) else
                  {d:c for d,c in x.items() if c} if isinstance(x,dict) else
                  {1:F(x)} if x else {})
    def __add__(a,b):
        v=a.v.copy()
        for d,c in M(b).v.items(): v[d]=v.get(d,0)+c
        return M(v)
    __radd__=__add__
    def __neg__(a): return M({d:-c for d,c in a.v.items()})
    def __sub__(a,b): return a+-M(b)
    def __rsub__(a,b): return M(b)+-a
    def __mul__(a,b):
        v={}
        for d,c in a.v.items():
            for e,h in M(b).v.items():
                g=gcd(d,e); k=(d//g)*(e//g)
                v[k]=v.get(k,0)+g*c*h
        return M(v)
    __rmul__=__mul__
    def inv(a):
        if not a.v: raise ZeroDivisionError
        if list(a.v)==[1]: return M(1/a.v[1])
        d=next(k for k in a.v if k!=1)
        p=int(next(iter(factorint(d))))
        conj=M({k:(-c if k%p==0 else c) for k,c in a.v.items()})
        return conj*(a*conj).inv()
    def __truediv__(a,b): return a*M(b).inv()
    def __rtruediv__(a,b): return M(b)*a.inv()
    def __eq__(a,b): return a.v==M(b).v
    def __lt__(a,b):
        v=(a-b).v
        if not v: return False
        if len(v)==1: return next(iter(v.values()))<0
        bits=16
        while True:
            lo=hi=F(0); den=1<<bits
            for d,c in v.items():
                q=isqrt(d*den*den)
                low,high=F(q,den),F(q+(q*q!=d*den*den),den)
                lo+=min(c*low,c*high); hi+=max(c*low,c*high)
            if hi<0:return True
            if lo>0:return False
            bits*=2
    def __repr__(a):
        return " + ".join(str(c)+(f"*sqrt({d})" if d!=1 else "") for d,c in sorted(a.v.items())) or "0"

def root(q):
    k,d=1,1
    for p,j in factorint(q.numerator*q.denominator).items():
        k*=int(p)**(j//2); d*=int(p)**(j%2)
    return M({d:F(k,q.denominator)}) if q else M(0)

def grid(n,ext,exact):
    n=F(n) if exact else float(n)
    e=F(1,12) if exact else 1/12
    a,c=(n*n-3)/12,(n*n+3)/12
    I=[(-1-e*ext[0],3+e*ext[1]),(1-e*ext[2],5+e*ext[3])]
    out=[]
    for t,(l,r) in enumerate(I):
        A,C=(a,c) if not t else (-a,5*c)
        vals=[("L",l),("R",r),("O",n*0),("Z",(-1 if not t else 5)*(n*n+1)/(n*n-3)),("T",-C/A)]
        for label,y in zip("lr",I[1-t]):
            b=C-A*y-1; disc=b*b+4*A*C*y
            if disc>=0:
                rad=root(disc) if exact else sqrt(disc)
                for sg,j in [("-", -1),("+",1)]:
                    vals.append((label+sg,(-b+j*rad)/(2*A)))
        if exact:
            vals=[(i,M(x)) for i,x in vals if l<=x<=r and A*x+C>=0]
        else:
            vals=[(i,x) for i,x in vals if l-1e-10<=x<=r+1e-10 and A*x+C>=-1e-10]
        out.append(dict(sorted(vals,key=lambda q:q[1])))
    return out

def weights(n,X,Y):
    z=n*n; m=-(z-3)/(z+9); W=480*z/(z+9)**2
    def two(V,m):return (m-V[0])*(V[1]-m)
    def law(V,m,var):
        if len(V)==2:return [(V[1]-m)/(V[1]-V[0]),(m-V[0])/(V[1]-V[0])]
        return [(var+(m-V[(i+1)%3])*(m-V[(i+2)%3]))/
                ((V[i]-V[(i+1)%3])*(V[i]-V[(i+2)%3])) for i in range(3)]
    H=two(X,m) if len(X)==2 else (W-two(Y,-5*m))/5
    return [5*q/6 for q in law(X,m,H)]+[q/6 for q in law(Y,-5*m,W-5*H)]

def design(n,X,Y,p,verify):
    a,c=(n*n-3)/12,(n*n+3)/12
    U=X+Y; h=len(X); N=len(U)
    g=[q*(a*u+c if i<h else -a*u+5*c) for i,(u,q) in enumerate(zip(U,p))]
    rem=g[:]; E={}
    for i,j in product(range(h),range(h,N)):
        J=min(rem[i],rem[j])
        E[i,j]=J; rem[i]-=J;rem[j]-=J
    margins=[]
    for i in range(N-1):
        if i+1==h:continue
        f=sum(J*(U[i]-U[j if i==k else k]) for (k,j),J in E.items() if i in (k,j))
        margins.append(f-p[i]*U[i])
        E[i,i+1]=margins[-1]/(U[i+1]-U[i])
    if verify:
        assert all(q==0 for q in rem) and min(E.values())>=0 and min(p)>0
        k,b,r=(n*n-3)/(4*n),(n*n+1)/(4*n),(n*n+3)/2
        V=[k*u+(b if i<h else -5*b) for i,u in enumerate(U)]
        T=5*(n*n+1)/(n*n+9)
        assert sum(p[:h])==F(5,6) and sum(p[h:])==F(1,6)
        for vec,rate in [(U,1),(V,r)]:
            assert sum(q*x*x for q,x in zip(p,vec))==T
            for i in range(N):
                assert sum(J*(vec[i]-vec[j if i==k else k]) for (k,j),J in E.items() if i in (k,j))==rate*p[i]*vec[i]
    return min(margins),E

def hunt(n,ext):
    R=grid(n,ext,False); n=float(n); out=[]
    for nh in [2,3]:
        for I,J in product(combinations(R[0],nh),combinations(R[1],5-nh)):
            X=[R[0][i] for i in I];Y=[R[1][i] for i in J]
            if any(y-x<1e-9 for U in [X,Y] for x,y in zip(U,U[1:])): continue
            p=weights(n,X,Y)
            if min(p)<1e-10:continue
            slack,_=design(n,X,Y,p,False)
            if slack>=-1e-10:
                out.append((sum(len(j)>1 for j in I+J),-slack,I,J))
    return sorted(out)

def cert(n,ext,I,J):
    R=grid(n,ext,True);n=F(n)
    X=[R[0][i] for i in I];Y=[R[1][j] for j in J]
    assert all(x<y for V in [X,Y] for x,y in zip(V,V[1:]))
    p=weights(n,X,Y)
    slack,E=design(n,X,Y,p,True)
    return X,Y,p,slack

base=(1,2,3,4)
for n in [3,4,6,8,12,24]:
    C=Counter()
    for ext in permutations(base):
        out=hunt(n,ext)
        for num,_,I,J in out:
            try: result=cert(n,ext,I,J)
            except AssertionError: continue
            C[num]+=1
            if (n==3 and C[num]==1) or (n==8 and ext==base):
                print("exact witness",n,ext,I,J,"X,Y,p,min horizontal prefix",result,flush=True)
            break
        else:C["no verified 5-site witness"]+=1
    print("verified at",n,dict(C),flush=True)

# Choose a reproducible pattern preference, then locate changes in the base
# extension family for a possible one-parameter exact interval check.
last=None
for n in [F(i,32) for i in range(79,641)]+[25,32,48,64,100,200]:
    out=hunt(n,base)
    keys=sorted((num,I,J) for num,_,I,J in out)
    pattern=keys[0] if keys else ()
    if pattern!=last: print("first mesh n with new pattern",n,pattern);last=pattern
```
