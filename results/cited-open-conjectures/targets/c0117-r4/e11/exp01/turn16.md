```python
from math import comb, factorial
from fractions import Fraction
from collections import Counter, defaultdict
import sympy as sp

# For the marked (theta,phi)=(0,1) grouping, locate the worst endpoint
# exactly. In column coordinates it is the hook (s-k+1,1,...,1):
# it simultaneously minimizes G=f^T/f-1 and maximizes J=(A*Bw)/f.
# In particular, if its score is nonnegative, EVERY first-hit group is
# nonnegative, without a cohort-order or transport assumption.
j,r = sp.symbols("j r", positive=True)  # j=k-1, s=j+r
s = j+r
G0 = (r-1)/(j+1)
J0 = s*j/(s-1)-1
P0 = s+1+G0-J0
# For 1<=r<=j, the maximally balanced lower endpoint is (2^r,1^(j-r)).
# The hook product there is the exact maximum of X=f^T(mu)/f^mu-1.
Xmax = r*(j+3-r)/((j+2)*(j+1-r))
P1 = P0+(2*G0-J0-Xmax)*Xmax
# Since 0<=E[X]<=Xmax and E[X^2]<=Xmax*E[X], the normalized
# hook score is at least min(P0,P1), regardless of the linear slope.
x,y = sp.symbols("x y", nonnegative=True)
def certify(expr, slope):
    # 1<=r, j>=slope*r. Clear denominators before substituting.
    num,den = sp.fraction(sp.cancel(expr))
    sub = {j:slope*(1+x)+y, r:1+x}
    pair = [sp.Poly(p.subs(sub,simultaneous=True),x,y) for p in (num,den)]
    if pair[1].nth(0,0)<0:
        pair=[-p for p in pair]
    return [tuple((min(p.coeffs()),p.nth(0,0),len(p.terms()))) for p in pair]

for slope in (sp.Rational(3,2),sp.Rational(40,27)):
    cert=[certify(p,slope) for p in (P0,P1)]
    ok=all(m>=0 and c>0 for pair in cert for m,c,n in pair)
    print("All endpoints and all marked cohorts strictly positive for j >=",
          slope,"*r:",ok,"(minimum,constant,terms) for numerators/denominators:",cert)

alpha=sp.symbols("alpha",positive=True)
num,den=sp.fraction(sp.cancel(P1.subs(r,alpha*j)))
limit=sp.factor(sp.Poly(num,j).LC()/sp.Poly(den,j).LC())
print("Limiting P1 on r=alpha*j, 0<alpha<1:",limit)

# Actual worst-endpoint scores computed independently from the first two
# lower-width hook moments. Check the predicted minimizer against ALL
# tableau endpoints on small rows, and test the high-width region beyond
# the certified cone using bounded-width counts instead of partitions.
S=140
T=2*S+3
C=[[comb(n,i) for i in range(n+1)] for n in range(T+1)]
E=[[b*(b-(row[i-1] if i else 0)) for i,b in enumerate(row)] for row in C]
C=[[a*a for a in row] for row in C]
fac=[factorial(i) for i in range(T+1)]
F=[[1]+[0]*T,[1]*(T+1)]
for w in range(1,S-1):
    old,cur=F[-2:]
    nxt=[]
    for n in range(len(cur)-1):
        if n<=w+1:
            nxt.append(fac[n])
        else:
            a=sum(e*cur[i]*cur[n+1-i] for i,e in enumerate(E[n]) if e)
            nxt.append(a-sum(C[n][i]*old[i]*nxt[n-i] for i in range(1,n+1)))
    F.append(nxt)
assert all(F[2][n]==comb(2*n,n)//(n+1) for n in range(S+3))

rows=[{():1}]
for n in range(1,26):
    out=defaultdict(int)
    for p,f in rows[-1].items():
        out[p+(1,)]+=f
        for i,b in enumerate(p):
            if not i or p[i-1]>b:
                out[p[:i]+(b+1,)+p[i+1:]]+=f
    assert sum(f*f for f in out.values())==fac[n]
    rows.append(out)

stats=defaultdict(Counter)
first={}
negative=defaultdict(list)
direct_checks=0
for n in range(2,S+1):
    for w in range(1,n):
        k,d=w+1,n-w
        L=F[w][n]-F[w-1][n]
        A=(n+1)*F[w][n]-F[w][n+1]
        V=(n+1)**2*F[w][n]-2*(n+1)*F[w][n+1]+F[w][n+2]-F[w-1][n+1]
        q,Y=A-L,V-2*A+L
        g0,j0=Fraction(n,k)-1,Fraction(n*w,n-1)-1
        worst=(n+1)*L-Y+(L+2*q)*g0-(L+q)*j0
        if n<=24:
            actual=[]
            for p,f in rows[n].items():
                if len(p)!=k:
                    continue
                gp=Fraction(rows[n+1][p+(1,)],f)-1
                jp=Fraction(n*rows[n-1][p[:-1]],f)-1 if p[-1]==1 else 0
                assert gp>=g0 and jp<=j0
                actual.append((n+1)*L-Y+(L+2*q)*gp-(L+q)*jp)
                direct_checks+=1
            assert min(actual)==worst
        if d<=w:
            hi=Fraction(d*(w+3-d),(w+2)*(w+1-d))
            p0=n+1+g0-j0
            p1=p0+(2*g0-j0-hi)*hi
            assert worst>=L*min(p0,p1)
        if worst<0:
            negative[n].append(k)
        for label,condition in (("all",True),("40r<=27j",40*d<=27*w),
                                ("r<=j",d<=w),("r<=2j",d<=2*w),
                                ("r<=3j",d<=3*w),("r<=4j",d<=4*w)):
            if condition:
                stats[label][(worst>0)-(worst<0)]+=1
                if worst<0:
                    first.setdefault(label,(n,k,worst/L))
print("Explicit endpoint checks of simultaneous hook minimum:",direct_checks)
for label,c in stats.items():
    print(label,"s<=140 (negative,tie,positive)",tuple(c[i] for i in (-1,0,1)),
          "first negative normalized score",first.get(label))
for n in (20,40,60,80,100,120,140):
    print("s =",n,"widths with a negative endpoint:",negative[n])
```
