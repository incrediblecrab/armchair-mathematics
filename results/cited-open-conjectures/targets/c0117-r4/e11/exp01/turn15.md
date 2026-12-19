```python
from math import comb
from fractions import Fraction as Fr
from collections import Counter
import sympy as sp

# Seek a uniform certificate for the latest first hit, r=s, at ANY width.
# Normalize its signed group by F_j(s-1)F_j(s), j=k-1. Write J=j^2,
# R=F_j(s)/F_j(s-1), T=F_j(s+1)/F_j(s), W=F_j(s+2)/F_j(s+1).
# These are successive means of X=|tr U(j)|^2 after tilting by X.
# Since 0<=X<=J, 0<=T-R and T(W-T)<=J(T-R): under the first tilt,
# E[X(X-R)^2]/R <= J Var(X)/R, and centering at T only improves it.
s,R,T,J = sp.symbols("s R T J", positive=True)
a0,a = s-R,s+1-T
c = (s+1)/(2*s)
# The normalized lower-width second moment V/F_j(s) is at most
# a^2+T(W-T). The normalized two-step moment D/F_j(s-1) is at
# least c*a0^2 by the double top-box hook ratio and Cauchy-Schwarz.
P = a0*((s+1)+a-a*a-J*(T-R))-s*a+c*(2*a-1)*a0*a0

# d=F_{j-1}(s)/F_j(s), d0 the analogous ratio at s-1.
# Inserting an arbitrary last letter proves (s+1)d<=T.
# Also J*d0>=R*d by the width-(j-1) growth bound. The correction
# to P is at least -(s+1)*a0*d+s*a*d0. Consequently BOTH P and
# P - a0*T + s*a*R*T/(J*(s+1)) being nonnegative suffices.
simple = P-a0*T
improved = P-a0*T+s*a*R*T/(J*(s+1))

# On the whole cone R>=1,T>=R,J>=T,s>=C*J, prove signs by a
# nonnegative monomial expansion. No sampled signs enter a certificate.
x,y,z,v = sp.symbols("x y z v", nonnegative=True)
def certify(expr, C):
    num,den = map(sp.factor,sp.fraction(sp.cancel(expr)))
    sub = {R:1+x,T:1+x+y,J:1+x+y+z,s:C*(1+x+y+z)+v}
    pn=sp.Poly(num.subs(sub,simultaneous=True),x,y,z,v)
    pd=sp.Poly(den.subs(sub,simultaneous=True),x,y,z,v)
    assert min(pd.coeffs())>=0 and pd.nth(0,0,0,0)>0
    return (min(pn.coeffs()),pn.nth(0,0,0,0),len(pn.terms()))

certs={}
for name,exprs in (("simple",[simple]),("improved",[P,improved])):
    for C in range(2,11):
        cert=[certify(expr,C) for expr in exprs]
        if all(m>=0 and const>0 for m,const,n in cert):
            certs[name]=C
            print(name,"uniform latest-hit certificate s >=",C,"* (k-1)^2;",
                  "(least nonzero coefficient,constant,number of terms)",cert)
            break
    if name not in certs:
        print(name,"no certificate at multipliers 2..10")

# Independently check the bound against every actual latest group up to 28.
from collections import defaultdict
N=28
rows=[{():1}]
for n in range(1,N+3):
    out=defaultdict(int)
    for p,f in rows[-1].items():
        out[p+(1,)]+=f
        for i,b in enumerate(p):
            if not i or p[i-1]>b:
                out[p[:i]+(b+1,)+p[i+1:]]+=f
    rows.append(out)
F=[[sum(f*f for p,f in row.items() if len(p)<=j) for j in range(N+1)]
   for row in rows]
cnt=Counter()
for n in range(2,N+1):
    for j in range(1,n):
        cap=j*j
        if n<cap:
            continue
        r,t,w=[Fr(F[i+1][j],F[i][j]) for i in (n-1,n,n+1)]
        assert 1<=r<=t<=w<=cap and t*(w-t)<=cap*(t-r)
        f0,f1=F[n-1][j],F[n][j]
        l0,l=F[n-1][j]-F[n-1][j-1],F[n][j]-F[n][j-1]
        A0,A=n*f0-f1,(n+1)*f1-F[n+1][j]
        V=(n+1)**2*f1-2*(n+1)*F[n+1][j]+F[n+2][j]-F[n+1][j-1]
        D=sum(f*rows[n+1][p+(1,1)] for p,f in rows[n-1].items() if len(p)==j)
        actual=Fr(A0*((n+1)*l+A-V)-n*A*l0+(2*A-l)*D,f0*f1)
        b0,b=n-r,n+1-t
        p=b0*((n+1)+b-b*b-cap*(t-r))-n*b+Fr(n+1,2*n)*(2*b-1)*b0*b0
        lower=min(p,p-b0*t+Fr(n,n+1)*b*r*t/cap)
        assert lower<=actual
        if "improved" in certs and n>=certs["improved"]*cap:
            assert lower>0
        cnt[(lower>0)-(lower<0)]+=1
print("Direct bounds, all 2<=k<=s<=28 with s>=(k-1)^2; (negative,tie,positive):",
      tuple(cnt[i] for i in (-1,0,1)))
```
