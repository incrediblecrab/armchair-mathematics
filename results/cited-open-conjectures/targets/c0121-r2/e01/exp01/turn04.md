```python
from math import comb, factorial
from collections import defaultdict
from fractions import Fraction
import sympy as sp

# Seek an all-powers certificate for this same family. Denote the two
# Pascal summands by P1,P2 and remove their common binomial factor H.
A,B,C,Y,i,v,s,t = sp.symbols("A B C Y i v s t", integer=True)
X=A+B; I=t+1-i; V=s+1-v
P1=((t,i),(C+Y-1,C-1),(s+1,v),(X,A))
P2=((t+1,i),(C+Y-1,C),(s,v),(X-1,A))

def change(expr,d):
    return sp.expand(expr.xreplace({k:k+w for k,w in d.items()})-expr)

def facstep(x,delta):
    return {0:sp.S.One,1:x+1,-1:1/x}[delta]

def step(pair,d):
    n,k=pair
    dn,dk=change(n,d),change(k,d)
    return facstep(n,dn)/(facstep(k,dk)*facstep(n-k,dn-dk))

def gains(P,Q,d):
    # Per-binomial gains in P(q)Q(q) / (P(q-1)Q(q+1)).
    rev={k:-w for k,w in d.items()}
    return [sp.factor(1/(step(p,rev)*step(q,d))) for p,q in zip(P,Q)]

for j,d in [('a',{A:1,Y:1,i:1,v:-1}),('b',{B:1,Y:1,i:1})]:
    g=gains(P1,P2,d)
    back=gains(P2,P1,d)
    expected=[(i+1)/i,(C+Y-1)/(C+Y),
              (v+1)/v if j=='a' else 1,(A+1)/A if j=='a' else 1]
    expected_back=[(I+1)*(i+1)/(i*(I-1)),
                   (C+Y-1)*(Y+1)/((C+Y)*(Y-1)),
                   (v+1)*(V+1)/(v*(V-1)) if j=='a' else 1,
                   (X-1)*(A+1)/(A*(X+1)) if j=='a'
                   else (X-1)*(B+1)/((X+1)*(B-1))]
    assert all(sp.cancel(a-b)==0 for a,b in zip(g+back,expected+expected_back))
    print(j,"forward factors",g,"reverse factors",back)
# The potentially adverse factors have the following cross-multiplied margins.
print("forward joint margin:",sp.expand((i+1)*(C+Y-1)-i*(C+Y)))
print("reverse h margin:",sp.expand((C+Y-1)*(Y+1)-(C+Y)*(Y-1)))
print("reverse a compensation:",sp.expand((V+1)*(X-1)-(V-1)*(X+1)))
print("reverse b compensation:",sp.expand((X-1)*(B+1)-(X+1)*(B-1)))
# Here C+Y-i=A+v; X-V=r-u with u=F-C-B+1.
Q=X*C*I/(t+1)+B*Y*V/(s+1)
for j,d in [('c',{C:1,v:1}),('e',{Y:1,i:1}),('f',{i:1,v:-1})]:
    assert change(change(Q,d),d)==0
    print(j,"normalized last factor has zero second difference")

# Independently verify the normal form and its boundary continuations against
# direct multiplication, including zero coefficients immediately outside support.
def bn(n,k): return comb(n,k) if 0<=k<=n else 0
units=[1<<(8*j) for j in range(6)]
a,b,c,d,e,f=units
R=(a+e+d,a+e,a+c+f,b+d+f,e+d+f)
S=(a+e+d,a+e,a+c+f,2*e+d,2*e,e+c+f,b+d+f)
T=(e+d,e,2*d,d,c+f)
W=(a+c,c+e,b+d,b+e)
def mul(P,terms):
    out=defaultdict(int)
    for k,n in P.items():
        for w in terms: out[k+w]+=n
    return dict(out)

def check(z,r,s,t,actual,hits):
    A,B,C,D,E,F=z
    m=r+s; N=m+t; X=A+B
    h=X+C+E-m; L=m+C-F
    Y=h-1-C; i=h-1-L; v=L-A; u=F-C-B+1
    I=t+1-i; V=s+1-v
    H=bn(r,u)*bn(N-F,D-N+h-2)
    if C==0:
        value=H*bn(t+1,i)*bn(s,v)*bn(X-1,A)
        assert value==actual
        hits[0]+=bool(actual)
    if Y==0:
        value=H*bn(t,i)*bn(s+1,v)*bn(X,A)
        assert value==actual
        hits[1]+=bool(actual)
    if C>=1:
        one=bn(t,i)*bn(C+Y-1,C-1)*bn(s+1,v)*bn(X,A)
        two=bn(t+1,i)*bn(C+Y-1,C)*bn(s,v)*bn(X-1,A)
        assert H*(one+two)==actual
        hits[2]+=bool(actual)
    if L==0 and A==v==0 and C>=1:
        assert H*bn(t,C)*bn(t+1-C,i-C)==actual
        hits[3]+=bool(actual)
    if X>=1 and Y>=0 and C+Y>=1:
        norm=Fraction(factorial(C+Y-1)*factorial(X-1),
                      factorial(C)*factorial(Y)*factorial(A)*factorial(B))
        Q=Fraction(X*C*I,t+1)+Fraction(B*Y*V,s+1)
        assert H*bn(t+1,i)*bn(s+1,v)*norm*Q==actual
        hits[4]+=bool(actual)
    if actual:
        assert min(u,r-u,Y,i,I,v,V,X-V)>=0

hits=[0]*5; tested=0
for N in range(8):
    for r in range(N+1):
        for s in range(N-r+1):
            t=N-r-s
            p={0:1}
            for terms,n in ((R,r),(S,s),(T,t),(W,1)):
                for _ in range(n): p=mul(p,terms)
            exterior=set()
            for k,ct in p.items():
                z=tuple((k//j)%256 for j in units)
                check(z,r,s,t,ct,hits)
                for j,q in zip(units,z):
                    if q and k-j not in p: exterior.add(k-j)
                    if k+j not in p: exterior.add(k+j)
            for k in exterior:
                check(tuple((k//j)%256 for j in units),r,s,t,0,hits)
            tested+=len(p)+len(exterior)
print("exact boundary/normal-form checks",tested,"nonzero case counts",hits)
```
