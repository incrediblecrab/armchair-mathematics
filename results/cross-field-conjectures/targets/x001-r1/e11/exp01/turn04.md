```python
import sympy as sp
from itertools import product

# For binary cuts f,g, the classical constraints on the equality face give
#   sum |R^T f| + sum |S g| <= sum P_ij |f_i-g_j|.
# Apply this to halfspace cuts of two point lists A_i,B_j in R^3.
# Integrating the threshold gives exactly |omega.(A_i-B_j)| on the right.
# For a zero-sum column h, the left integral is at least |omega.sum h_i A_i|
# by the triangle inequality. Spherical averaging then gives Euclidean norms.
p,q,z,x = sp.symbols("p q z x", real=True)
A = sp.Matrix([p**2, 2*p, 0])
B = sp.Matrix([1-q**2, 0, 2*q])
delta = A-B
assert sp.expand(delta.dot(delta) - (1+p**2+q**2)**2) == 0
print("cross distance exactly 1+p^2+q^2; spherical mean factor:",
      sp.integrate(abs(x)/2, (x,-1,1)))

# Verify that the Euclidean norm on each side is exactly the radical
# obtained by maximizing over its free unit vector, for a generic ray.
k = sp.symbols("k0:4", real=True)
h0 = sp.symbols("h0:3", real=True)
h = (*h0,-sum(h0))
linear = sum(a*b for a,b in zip(h,k))
quad = sum(a*b*b for a,b in zip(h,k))
for point,var in [(A,p),(B,q)]:
    mix = sum((a*point.subs(var,b) for a,b in zip(h,k)), sp.zeros(3,1))
    assert sp.expand(mix.dot(mix)-quad**2-4*linear**2) == 0
print("both zero-sum ray radicals agree exactly with lifted norms")

# Attainment with both sides active, every pinned marginal positive and
# one free setting on each side. Extra pins split an anchor's weight.
c,s = (1-z*z)/(1+z*z), 2*z/(1+z*z)
for n,m in [(3,3),(3,4),(4,4)]:
    M = sp.zeros(n+1,m+1)
    for i,j in product(range(2),range(2,m)):
        M[i,j] = sp.Rational(1,4*(m-2))
    for i,j in product(range(2,n),range(2)):
        M[i,j] = sp.Rational(1,4*(n-2))
    M[0,m],M[1,m] = sp.Rational(1,4),-sp.Rational(1,4)
    M[n,0],M[n,1] = sp.Rational(1,4),-sp.Rational(1,4)
    scores = [sum(map(abs,M.T*sp.Matrix((1,)+tail)))
              for tail in product((-1,1),repeat=n)]
    beta = max(scores)
    P,R,S = M[:n,:m],M[:n,m],M[n,:m].T
    d,e = P*sp.ones(m,1),P.T*sp.ones(n,1)
    FA = sum(r*r/a for r,a in zip(R,d))
    FB = sum(r*r/a for r,a in zip(S,e))
    def settings(k):
        return sp.Matrix([[c,s],[c,-s]]+[[1,0]]*(k-2)+[[0,1]])
    H = (settings(n).T*M*settings(m)).applyfunc(sp.factor)
    norm2 = sp.factor(sum(v*v for v in H))
    assert H == sp.diag(c,s).applyfunc(sp.factor)
    assert beta == norm2 == FA+FB == 1
    print("pins",(n,m),"beta",beta,"F at zero free biases",(FA,FB),
          "H at z=1/8",H.subs(z,sp.Rational(1,8)).tolist(),
          "Frobenius squared identically",norm2)
```
