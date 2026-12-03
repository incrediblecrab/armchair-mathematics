```python
import sympy as s
from fractions import Fraction as F

# Test whether the formal growing-term reversals for antipodal doubles
# survive a local integrality condition. No diameter or valency cutoff
# in the symbolic identities. Here z stands for q**d.
q, z, t = s.symbols("q z t", positive=True)
beta = q + 1/q
U = lambda t: (z/t-t)/(z-1)
u1, u2 = U(q), U(q**2)
# Bipartiteness, applied to the cosine recurrence, determines c_i/k.
C = lambda t: s.factor((u1*U(t)-U(q*t))/(U(t/q)-U(q*t)))
k = s.factor(1/C(q))
mu = s.factor(k*C(q**2))
print("symmetric antipodal: c_i/k =", C(t), "k =", k, "c2 =", mu)

# For vertices y,z' at distance two, project the sum of the unit
# embedding vectors of their mu common neighbors onto span(y,z').
# All distinct common neighbors are at distance two in a bipartite graph.
coef = s.factor(mu*u1/(1+u2))
residual = s.factor(mu*(1+(mu-1)*u2)-2*mu**2*u1**2/(1+u2))
print("projection coefficient minus mu/beta:",s.factor(coef-mu/beta),
      "squared residual:",residual)
assert residual == 0 and s.factor(coef-mu/beta) == 0

# Choose x with y,z' both at distance 2 from x: take a common
# neighbor w of x and two other neighbors of w. For valency >=3
# this configuration always exists. Its integer triple-intersection
# number counts the common neighbors of y,z' at distance 1 from x.
gamma = s.factor((2*coef*U(t)-mu*U(q*t))/(U(t/q)-U(q*t)))
excess = s.factor(gamma.subs(t,q**2)-1)
print("gamma_i =", gamma, "gamma_2 - 1 =",excess)
assert s.factor(excess - z*q**2*(q**2-1)**2/(z+q**4)**2) == 0
# z >= q**6 for d >= 6. Certify the strict upper bound by positive
# coefficients after q=1+h and z=q**6+j, h>0, j>=0.
h,j = s.symbols("h j", nonnegative=True)
upper = s.Poly(((z+q**4)**2-z*q**2*(q**2-1)**2).subs(z,q**6+j).subs(q,1+h),h,j)
print("gamma_2 < 2 certificate: minimum nonzero coefficient",
      min(upper.coeffs()),"constant",upper.coeff_monomial(1))
assert min(upper.coeffs()) > 0 and upper.coeff_monomial(1)>0
for d,Q in [(5,2),(6,2),(12,2),(13,2),(15,3)]:
    subs={q:Q,z:Q**d}
    print("formal symmetric",d,Q,"k",k.subs(subs),"mu",mu.subs(subs),
          "required gamma2",s.factor(1+excess.subs(subs)))

# Investigate the SAME common-neighbor obstruction away from antipodality.
# For bipartite Q-order with E(theta_1) first and beta>2, the primal
# eigenvalues in Q-order are decreasing (dual radial difference Perron
# eigenvector) and symmetric about zero, hence theta_1/k=U(q).
# Write normalized gaps as (1-w)*q**(1-i)+w*q**(i-1).
w = s.symbols("w", real=True)
V = lambda t: 1-(1-u1)*((1-w)*q*(1-1/t)+w*(t-1))/(q-1)
assert s.factor(V(q)-u1)==0
CC = lambda t: s.factor((u1*V(t)-V(q*t))/(V(t/q)-V(q*t)))
K=s.factor(1/CC(q))
M=s.factor(K*CC(q**2))
v2=V(q**2)
delta=s.factor((1+(M-1)*v2)*(1+v2)-2*M*u1**2)
print("general bipartite k:",K)
print("normalized projection slack factorized:",delta)
ws=s.factor((U(q)-U(q**2)-(1-u1)/q)/((1-u1)*(q-1/q)))
print("symmetric growth weight:",ws,"slack there:",s.factor(delta.subs(w,ws)))
print("slack at pure decay:",s.factor(delta.subs(w,0)))
```
