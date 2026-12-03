```python
import sympy as S
from itertools import combinations

def c2(x): return x*(x-1)/2
def c3(x): return x*(x-1)*(x-2)/6

# Verify the coordinate change, the volume, and the obstruction at a
# saturated edge as polynomial identities (not evaluations at sample points).
k, T, n = S.symbols("k T n")
b = S.symbols("b:5")
s = S.symbols("s:5")
edges = [(0,1),(0,2),(0,3),(1,2),(1,3)]
def elem(xs,j):
    return sum(S.prod(v) for v in combinations(xs,j))
def P(a,b,s):
    return (c3(a-1)-sum((a-x-1)*c2(x)+c3(x) for x in b)
            -sum(c3(w)+(b[i]+b[j])*c2(w)+b[i]*b[j]*w
                 for (i,j),w in zip(edges,s)))
a = k+sum(b)
linear = [c2(k-1)-sum(c2(w) for e,w in zip(edges,s) if i in e)
          for i in range(len(b))]
weight = dict(zip(edges,s))
multi = (c3(k-1)-sum(map(c3,s))+sum(x*y for x,y in zip(b,linear))
         +sum((k-1-weight.get((i,j),0))*b[i]*b[j]
              for i,j in combinations(range(len(b)),2)) + elem(b,3))
assert S.expand(P(a,b,s)-multi)==0
V = (a**3-sum((3*a-2*x)*x**2 for x in b)
     -sum(w**3+3*(b[i]+b[j])*w**2+6*b[i]*b[j]*w
          for (i,j),w in zip(edges,s)))
assert S.expand(6*P(T*a,[T*x for x in b],[T*w for w in s])).coeff(T,3)==S.expand(V)
only = dict(zip(s,(k,0,0,0,0)))
assert S.expand(V.subs(only).subs(dict.fromkeys(b[2:],0)))==0
assert S.expand(multi.subs(only).subs({b[0]:0,b[1]:0,b[2]:1,b[3]:0,b[4]:0}))==0
print("multiaffine identity, volume, saturated-edge obstruction and one-unit repair: exact")

# Scalar inequalities for a potential all-n lower-bound certificate.
# For max edge t<=k-3, charge C3(s) against s^2, using sum(s^2)<=k(k+B)
# at a minimal corner of total pair mass B. A paying leaf's incident edges
# each have weight at most floor((k-1)/2) whenever it is not the isolate.
x = S.symbols("x", nonnegative=True)
def certify(label,expr,start):
    num,den = S.fraction(S.factor(S.cancel(expr.subs(k,start+x))))
    if S.Poly(den,x).LC()<0: num,den=-num,-den
    assert min(S.Poly(num,x).all_coeffs())>=0
    assert min(S.Poly(den,x).all_coeffs())>=0 and den.subs(x,0)>0
    print(label, "=", S.factor(num), "/", S.factor(den), "with k =",start,"+ x")

f = (k-4)*(k-5)/(6*(k-3)) # C3(k-3)/(k-3)^2
certify("small-edge constant margin",c3(k-1)-k**2*f,6)
certify("small-edge per-unit margin",c2(k-1)-2*c2((k-1)/2)-k*f,6)

# If t=k-q with q<=2, every disjoint edge has zero cubic cost.
# Each endpoint row outside t has sum <= q+B. For q=1,2 allow q
# free units in each row, and charge any excess at C3(t)/(t-q).
for q in (1,2):
    t=k-q
    certify("two endpoint rows, q="+str(q),c2(k-1)-2*c3(t)/(t-q),q+3)
# For t=k use one free unit in each row and charge at C3(k)/(k-1).
certify("two endpoint rows, saturated",c2(k-1)-2*c3(k)/(k-1),3)
# q=2, no required isolate mass: up to two units of additional Euler
# cost per unit of leaf mass, but B<=k-4 at a non-isolate corner.
certify("q=2 residual constant margin",c3(k-1)-c3(k-2)-2*(k-4),5)

a0=n+1
pseed = c3(a0-1)-((a0-(n-1)-1)*c2(n-1)+c3(n-1))-(2*n+1)*c3(S.Integer(1))
vseed = a0**3-(3*a0-2*(n-1))*(n-1)**2-(2*n+1)
print("symbolic seed:", S.factor(pseed), S.factor(vseed))
```
