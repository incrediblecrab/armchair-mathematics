```python
import sympy as sp

# Remove uniform sweeping from the signed helicity overlap BEFORE taking a
# positive part. Lift all three fields by the same Poisson semigroup e^(-s|D|).
# Write U for the lifted velocity, a,b for the lifted helicity derivatives.
# Then d_s U=-(a+b), d_s a=-curl a, d_s b=curl b. Consequently
# d_s(a x b)=-div(a tensor b + b tensor a - (a.b)I).
# Integrating by parts and using div U=0 gives the exact signed identity
# S = -4 integral_{s>0,x} a . strain(U) b. Test its sign and normalization.

x,y,z,s,c = sp.symbols("x y z s c", real=True)
r=sp.sqrt(2)
def curl(v):
    J=v.jacobian([x,y,z])
    return sp.Matrix([J[2,1]-J[1,2],J[0,2]-J[2,0],J[1,0]-J[0,1]])
def densities(U):
    L=-U.diff(s)
    a,b=(L+curl(U))/2,(L-curl(U))/2
    J=U.jacobian([x,y,z])
    return 2*U.dot(a.cross(b)), -2*a.dot((J+J.T)*b)

# A drift plus a polarized shear has pointwise boundary overlap of either
# sign but ZERO lifted strain transfer pointwise, at every lift height.
U=sp.Matrix([c,sp.exp(-s)*sp.cos(x),0])
T,Q=densities(U)
assert sp.simplify(T-c*sp.exp(-2*s)*sp.sin(x)*sp.cos(x))==0
assert sp.simplify(Q)==0
print("shear: boundary positive mean for c>0 is c/(2*pi); lifted density:",Q)

# The lift retains the nonzero transfer of the earlier mixed-helicity triad.
# Compute torus averages by exact Fourier constant-term extraction.
X,Y=sp.symbols("X Y", nonzero=True)
def mean(expr):
    expr=sp.expand(expr.rewrite(sp.exp))
    terms=[]
    for term in sp.Add.make_args(expr):
        k=sp.simplify(term.diff(x)/term)
        l=sp.simplify(term.diff(y)/term)
        if k==0 and l==0:
            terms.append(term.subs({x:0,y:0}))
    return sp.simplify(sum(terms))

U=sp.Matrix([0,sp.exp(-s)*sp.cos(x),
             sp.exp(-s)*sp.cos(y)+sp.exp(-r*s)*sp.sin(x+y)])
T,Q=densities(U)
avgT,avgQ=mean(T),mean(Q)
assert sp.simplify(avgQ+avgT.diff(s))==0
assert sp.simplify(avgT.subs(s,0)-(r-1)/4)==0
total=sp.integrate(avgQ,(s,0,sp.oo))
assert sp.simplify(total-(r-1)/4)==0
print("triad: mean lifted density:",sp.factor(avgQ))
print("integral over lift height:",sp.simplify(total))
```
