```python
from math import comb
from sympy import symbols, prod, expand, cancel

# T sends binom(n,j) to Z^j, with X=1+2Z. Formal parameters encode
# every binomial degree at once, so these checks have no dilation cutoff.
Z,u,v,q = symbols("Z u v q")
X = 1+2*Z
# T((1+u)^n)=1/(1-uZ). The derivative-product series on these
# generators is geometric. Its denominator must give T(((1+u)(1+v))^n).
den = (1-u*Z)*(1-v*Z)-u*v*(X**2-1)/4
assert expand(den-(1-(u+v+u*v)*Z)) == 0
print("Pointwise multiplication: universal diamond identity verified.")

def dd(nodes, vals):
    return sum(a/prod(x-y for j,y in enumerate(nodes) if j!=i)
               for i,(x,a) in enumerate(zip(nodes,vals)))

for r in (2,3):
    z = symbols("z:"+str(r))
    A = prod(1-q*x for x in z)
    V = prod(z[i]-z[j] for i in range(r) for j in range(i+1,r))
    # For binomial input of total degree l, the weak-composition sum is
    # binom(sum(a)+r-1,l+r-1). Its normalized transform is
    # [q^(l+r-1)] (1+q)^(r-1)/A. J removes the first r-1 terms.
    J = ((1+q)**(r-1)/A).series(q,0,r-1).removeO()
    # Check all l simultaneously against the divided difference of
    # (Z*(1+Z))^(r-1)*Z^l, clearing A and the Vandermonde.
    num = 0
    for i,x in enumerate(z):
        weight = cancel(V/prod(x-y for j,y in enumerate(z) if j!=i))
        num += weight*(x*(1+x))**(r-1)*prod(1-q*y for j,y in enumerate(z) if j!=i)
    assert expand(q**(r-1)*num - V*((1+q)**(r-1)-A*J)) == 0

    f,g = symbols("f:"+str(r)),symbols("g:"+str(r))
    assert cancel(dd(z,[a*b for a,b in zip(f,g)])-
                  sum(dd(z[:i+1],f[:i+1])*dd(z[i:],g[i:]) for i in range(r))) == 0
    print("Gate arity",r,": universal redistribution and divided-difference product rule verified.")

# In a difference of two basis simplices with four barycentric positions,
# each coordinate has disjoint positive and negative parts. The shared
# unused mass gives one further geometric series.
a,b = symbols("a b")
F = (1-a*b)**3/((1-a)**4*(1-b)**4)
assert cancel((1/(1-a)+b/(1-b))**4/(1-a*b)-F)==0
U,W = symbols("U W")
norm = ((1-a)*(1-b)*F).subs({a:(U-1)/(U+1), b:(W-1)/(W+1)})
assert cancel(norm-(U+W)**3/8)==0
print("Code interface: exact signed-simplex fiber series; normalized block (U+W)^3/8.")

nodes = symbols("x:3")
for r,ex,ey in [(2,1,nodes[0]+nodes[1]),(3,0,1)]:
    z=nodes[:r]
    assert cancel(dd(z,z)-ex)==0
    assert cancel(dd(z,[x*x-1 for x in z])-ey)==0
print("Divided differences of X and X^2-1 close with nonnegative atom coefficients.")
```
