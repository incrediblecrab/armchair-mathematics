```python
from fractions import Fraction as F
from itertools import combinations, permutations, product
from collections import Counter
import math
import sympy as s
import numpy as np

# Eliminate conductances before searching. At a prefix of one rail with total
# cross budget g, the least possible opposite-abscissa sum is
# max_y [y*g - sum_{z<y} (y-z)*budget(z)]. Increasing-order matching attains
# all these minima simultaneously, for prefixes on BOTH rails.
def grid(n,ext,exact):
    if exact:
        n=s.Rational(n)
        ex=[s.Rational(q)/12 for q in ext]
        sqrt=s.sqrt
    else:
        n=float(n)
        ex=[float(q)/12 for q in ext]
        sqrt=math.sqrt
    z=n*n
    a=(z-3)/12
    c=(z+3)/12
    intervals=[(-1-ex[0],3+ex[1]),(1-ex[2],5+ex[3])]
    rails=[]
    for t,(l,r) in enumerate(intervals):
        A,C=(a,c) if t==0 else (-a,5*c)
        vals=[("L",l),("R",r),("O",0*n),("Z",(-1 if t==0 else 5)*(z+1)/(z-3)),("T",-C/A)]
        for label,v in zip("lr",intervals[1-t]):
            B=C-A*v-1
            D=B**2+4*A*C*v
            if D>=0:
                vals.extend([(label+"-",(-B-sqrt(D))/(2*A)),(label+"+",(-B+sqrt(D))/(2*A))])
        if exact:
            vals=[(k,x) for k,x in vals if l<=x<=r and A*x+C>=0]
        else:
            vals=[(k,x) for k,x in vals if l-1e-10<=x<=r+1e-10 and A*x+C>=-1e-10]
        # Comparison only determines search order. The exact verifier explicitly
        # checks that the abscissae in every support are strictly increasing.
        vals.sort(key=lambda q:float(q[1]))
        rails.append(dict(vals))
    return rails

def laws(n,X,Y):
    z=n*n
    m=-(z-3)/(z+9)
    h,d=m,-5*m
    W=480*z/(z+9)**2
    def var2(X,m): return (m-X[0])*(X[1]-m)
    def law(U,m,V):
        if len(U)==2:
            return [(U[1]-m)/(U[1]-U[0]),(m-U[0])/(U[1]-U[0])]
        return [(V+(m-U[(i+1)%3])*(m-U[(i+2)%3]))/
                ((U[i]-U[(i+1)%3])*(U[i]-U[(i+2)%3])) for i in range(3)]
    H=var2(X,h) if len(X)==2 else (W-var2(Y,d))/5
    D=W-5*H
    return [[5*p/6 for p in law(X,h,H)],[p/6 for p in law(Y,d,D)]]

def slacks(n,X,Y,P):
    a,c=(n*n-3)/12,(n*n+3)/12
    U=[X,Y]
    G=[[p*(a*u+c) for u,p in zip(X,P[0])],[p*(-a*u+5*c) for u,p in zip(Y,P[1])]]
    S=[]
    for t in (0,1):
        mass=work=0
        for u,g,p in zip(U[t][:-1],G[t][:-1],P[t][:-1]):
            mass+=g
            work+=(g-p)*u
            for j,y in enumerate(U[1-t]):
                S.append(work-y*mass+sum((y-v)*b for v,b in zip(U[1-t][:j],G[1-t][:j])))
    return S

def hunt(n,ext):
    R=grid(n,ext,False)
    n=float(n)
    out=[]
    for nh in (2,3):
        for I,J in product(combinations(R[0],nh),combinations(R[1],5-nh)):
            X=[R[0][i] for i in I];Y=[R[1][j] for j in J]
            if any(v-u<1e-8 for U in (X,Y) for u,v in zip(U,U[1:])): continue
            P=laws(n,X,Y)
            if min(P[0]+P[1])<1e-9: continue
            S=slacks(n,X,Y,P)
            if min(S)<-1e-9: continue
            out.append((sum(len(k)>1 for k in I+J),-min(S),I,J))
    return sorted(out)

def certify(n,ext,I,J):
    n=s.Rational(n)
    R=grid(n,ext,True)
    U=[[R[t][i] for i in seq] for t,seq in enumerate((I,J))]
    red=s.radsimp
    X,Y=U
    assert all(red(v-u)>0 for V in U for u,v in zip(V,V[1:]))
    P=[[red(x) for x in rail] for rail in laws(n,X,Y)]
    assert min(P[0]+P[1])>0
    S=list(map(red,slacks(n,X,Y,P)))
    assert all(x>=0 for x in S),S
    k,b,r=(n*n-3)/(4*n),(n*n+1)/(4*n),(n*n+3)/2
    T=5*(n*n+1)/(n*n+9)
    xy=[(u,k*u+b) for u in X]+[(u,k*u-5*b) for u in Y]
    p=P[0]+P[1]
    assert red(sum(P[0])-s.Rational(5,6))==red(sum(P[1])-s.Rational(1,6))==0
    assert all(red(sum(m*f(*v) for m,v in zip(p,xy))-target)==0
               for f,target in [(lambda u,v:u,0),(lambda u,v:v,0),(lambda u,v:u*v,0),
                                (lambda u,v:u*u,T),(lambda u,v:v*v,T)])
    # Construct and verify the actual design, not just the prefix criterion.
    a,c=(n*n-3)/12,(n*n+3)/12
    G=[[red(p*(a*x+c)) for p,x in zip(P[0],X)],[red(p*(-a*y+5*c)) for p,y in zip(P[1],Y)]]
    assert min(G[0]+G[1])>=0
    E={}
    for i,j in product(range(len(X)),range(len(Y))):
        q=min(G[0][i],G[1][j])
        E[i,len(X)+j]=q
        G[0][i],G[1][j]=red(G[0][i]-q),red(G[1][j]-q)
    assert all(v==0 for v in G[0]+G[1])
    for offset,V in [(0,X),(len(X),Y)]:
        for i in range(offset,offset+len(V)-1):
            f=sum(q*(xy[i][0]-xy[j if i==h else h][0]) for (h,j),q in E.items() if i in (h,j))
            E[i,i+1]=red((f-p[i]*xy[i][0])/(xy[i+1][0]-xy[i][0]))
    assert min(E.values())>=0
    for i,v in enumerate(xy):
        for d in (0,1):
            assert red(sum(q*(v[d]-xy[j if i==h else h][d]) for (h,j),q in E.items() if i in (h,j))
                       -p[i]*v[d]*[1,r][d])==0
    return min(S),p

base=(1,2,3,4)
for n in [3,4,6,8,12,24]:
    C=Counter()
    for ext in permutations(base):
        out=hunt(n,ext)
        if not out:
            C["no 5-site basis"]+=1
            continue
        num,negmargin,I,J=out[0]
        # Verify every rational 5-site solution exactly and one representative
        # of each radical count at this rate; other radical solutions are leads.
        if not num or C[num]==0:
            slack,p=certify(n,ext,I,J)
            if num:
                print("exact radical example",n,ext,I,J,"min prefix slack",slack,flush=True)
        C[num]+=1
    print("n",n,"counts by number of opposite-leaf sites",dict(C),flush=True)

# Look for a small collection of five-site patterns covering the standard
# asymmetric extensions as n varies, before attempting interval certificates.
cover=Counter(); misses=[]
for nf in [F(i,32) for i in range(79,641)]+[25,32,48,64,100]:
    out=hunt(nf,base)
    if not out: misses.append(str(nf)); continue
    cover[out[0][2:]]+=1
print("base best patterns/counts",cover)
print("5-site misses",len(misses),misses[:50])
```
