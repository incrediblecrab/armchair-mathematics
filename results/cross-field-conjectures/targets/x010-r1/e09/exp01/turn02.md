```python
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
import sympy as sp

# Local coordinates are reflected for the negative group, so in both groups
# the leaf is locally (2,-2) and its short side is (1,1) +/- e*(1,-q).
def lift(t, s, e):
    q = (t, s)
    h = [e*(z-1)/2 for z in q]
    a = [4/(1-x*x) for x in h]
    R = [e*b*(z-3)/4 for b,z in zip(a,q)]
    G = 3 + e**2*sum(b*(z-3)**2 for b,z in zip(a,q))/32
    leaf = [G + e*sum(R)/2 - b*(1+e*x)/2 for b,x in zip(a,h)]
    X, p, J = [], [], {}
    for i,z in enumerate(q):
        g = 1-2*i
        X.append((2*g,-2*g))
        p.append(leaf[i])
        for j,sg in enumerate((1,-1),1):
            X.append((g*(1+sg*e),g*(1-sg*e*z)))
            p.append(a[i]*(1+sg*h[i])/2)
            J[3*i,3*i+j] = leaf[i]
        J[3*i+1,3*i+2] = (2*(a[i]-leaf[i])-G)/4
    for i,j in product(range(2),repeat=2):
        J[1+i,4+j] = (G + (1-2*i)*R[0] + (1-2*j)*R[1])/4
    N = sum(p)
    gain = e**2*sum(b*(3*z-1)*(3-z) for b,z in zip(a,q))/(10*N)
    return X,p,J,N,gain

def residuals(X,p,J):
    f = [[-w*u,-3*w*v] for (u,v),w in zip(X,p)]
    for (i,j),w in J.items():
        for k in (0,1):
            d = w*(X[i][k]-X[j][k])
            f[i][k] += d
            f[j][k] -= d
    return [x for pair in f for x in pair]

t,s,e = sp.symbols("t s e")
X,p,J,N,gain = lift(t,s,e)
res = residuals(X,p,J)
# Use unnormalized surplus so that the identity has only two small denominators.
surplus = e**2*sum(4*(3*q-1)*(3-q)/(1-(e*(q-1)/2)**2)
                   for q in (t,s))/10
res += [sum(w*x[k]**2 for w,x in zip(p,X)) - sp.Rational(8,5)*N - surplus
        for k in (0,1)]
assert all(sp.cancel(r)==0 for r in res)
print("Symbolic zero residuals: 12 force equations and 2 factored moment surpluses.")
print("A=B=8/5+e^2*sum_q a_q*(3*q-1)*(3-q)/(10*N).")

# Uniform rational bounds, 1/3 < q < 3 and 0 < e <= 1/16.
E = F(1,16)
amax = 4/(1-E**2)
rmax = 3*E*amax/4
gmax = 3+E**2*18*amax/32
pmin = 3-E*rmax-amax*(1+E**2)/2
pmax = gmax-2*(1-E**2)
kmin = (2*(4-pmax)-gmax)/4
crossmin = (3-2*rmax)/4
assert min(pmin,kmin,crossmin)>0
print("Uniform raw lower bounds: leaf mass/cable, within-side cable, cross cable:",
      pmin,kmin,crossmin)

slopes = list(map(F,("1/2","2/3","1","3/2","2","5/2")))
for den in (16,64,256):
    gaps = []
    for t,s in combinations_with_replacement(slopes,2):
        X,p,J,N,gain = lift(t,s,F(1,den))
        assert min(p)>0 and min(J.values())>0 and gain>0
        assert not any(residuals(X,p,J))
        assert all(sum(w*x[k]**2 for w,x in zip(p,X))/N == F(8,5)+gain
                   for k in (0,1))
        if t!=s:
            gaps.append((gain,t,s))
    print("eps=1/"+str(den),"exact unequal-grid lift gap range:",min(gaps),max(gaps))
t,s,e = F(1,2),F(2,3),F(1,256)
X,p,J,N,gain = lift(t,s,e)
print("Closest full-LP grid case: t,s,e =",t,s,e)
print("Explicit lift min(A,B) =",F(8,5)+gain,"gain =",gain)
```
