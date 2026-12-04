```python
from fractions import Fraction as F
from itertools import combinations

r = F(47,15)
a,b,c,d = F(437,430),F(117,215),F(11,10),F(13,60)
h = lambda u: a+b*u
l = lambda u: -c+d*u
H = lambda u: (u,h(u))
L = lambda u: (u,l(u))
x,y = -F(37,39),-F(3,26)
zero,tan = c/d,r*c/((r-1)*d)
X = [H(x),L(y),L(zero),L(tan)]
Amax = -x*c/d
# Exact LP dual identity, valid even without restricting to dictionary sites:
# E[(u-x)(v-l(u))] = -d*A-x*c >= 0.
# It is saturated on X. Interpolate the lower masses from moments 0,1,2.
p0 = c/(h(x)-l(x))
m0,m1,m2 = 1-p0,-p0*x,Amax-p0*x*x
s = [y,zero,tan]
p = [p0]
for i in range(3):
    j,k = [z for q,z in enumerate(s) if q!=i]
    p.append((m2-(j+k)*m1+j*k*m0)/((s[i]-j)*(s[i]-k)))
print("X:",X,"masses:",p)
assert min(p)>0 and sum(p)==1

# Normal equilibrium on the lower rail fixes each cross-edge conductance.
# Route residual horizontal forces along the lower rail in abscissa order.
J = {(0,i):p[i]*(d*u-r*v)/(h(x)-l(x)) for i,(u,v) in enumerate(X[1:],1)}
f = [p[i]*X[i][0]-J[0,i]*(X[i][0]-x) for i in range(1,4)]
assert sum(f)==0
for i in (1,2):
    J[i,i+1] = -sum(f[:i])/(X[i+1][0]-X[i][0])
assert min(J.values())>=0
print("nonzero J:",{k:v for k,v in J.items() if v})

def check(X,p,J):
    assert min(p)>0 and sum(p)==1 and min(J.values())>=0
    for i,(u,v) in enumerate(X):
        for g,rate in enumerate((1,r)):
            assert sum(J.get(tuple(sorted((i,j))),0)*(X[i][g]-X[j][g])
                       for j in range(len(X)) if j!=i)==p[i]*rate*X[i][g]
    return tuple(sum(pi*xi[g]**2 for pi,xi in zip(p,X)) for g in (0,1))
A,B=check(X,p,J)
assert A==Amax and A>1 and B+b*d*A==a*c==1+b*d
print("exact rail LP max A:",A,"B there:",B)
Y=[H(0),L(0)]
q=[c/(a+c),a/(a+c)]
K={(0,1):r*q[0]*q[1]}
A0,B0=check(Y,q,K)
w=1/A
print("vertical pair:",Y,q,K,"moments:",(A0,B0))
print("weight on max-A design:",w,"mixed moments:",(w*A,w*B+(1-w)*B0))
assert (w*A,w*B+(1-w)*B0)==(1,1)

cap=(8*c+a)/(4*d-b)
print("half-time cap/lower tangency:",cap,tan)
# Opposite moving hub (q, intercept+slope*q): K=q*D+G.
# Same-rail hub: K=(u-q)*(r*f(u)-f'(u)*u).
for f,left,right,intercept,slope in [(h,x,F(31),-c,d),(l,y,tan,a,b)]:
    D=[slope*z-r*f(z) for z in (left,right)]
    M=max(abs(left),abs(right))*((r-1)*max(abs(f(left)),abs(f(right)))+abs(intercept))
    assert D[0]*D[1]>0 and min(map(abs,D))>1 and M<2000
    print("opposite moving hub D endpoints, |G| upper bound:",D,M)
```
