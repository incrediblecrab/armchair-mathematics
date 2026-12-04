```python
# Full-space Lagrangian step in L² ∩ C^(0,1/2) for the displacement
# gradient. The div-curl inverse is estimated as ONE matrix convolution,
# not as two successive Riesz transforms. No shell is evolved separately.
from fractions import Fraction as F
from math import factorial, isqrt

G,H = 3632,137516  # turn 9: full Frobenius sup roofs for Du0,D²u0
R,ell = 129,F(1,80)
# Dilation with amplitude <= lambda cannot increase either sup roof.
# Supports after dilation lie in B_R. Normalize the field norm by
# N(f)=max(||f||inf, sqrt(ell)[f]_(1/2), ||f||2/sqrt(vol B_R)).
# |Du(x)-Du(y)| <= min(2G,H|x-y|).
assert 2*G*H*ell <= G**2

# For Z=(div xi,curl xi), write M=d I +/- [omega]_cross, up to signs.
# ||M||op<=|Z| and ||M||F<=sqrt(3)|Z|. The contact term is M/3;
# the remaining kernel is M (3nn^T-I)/(4*pi*r^3). Its angular factor
# has Frobenius norm sqrt(6). The L² map Z -> grad xi has norm <=1
# by Plancherel and the orthogonal longitudinal/transverse decomposition.
def root_up(x,k=10**7):
    n=isqrt((x*k*k).numerator//(x*k*k).denominator)
    return F(n if n*n==x*k*k else n+1,k)
K=root_up(F(6))
contact=root_up(F(1,3))
logbound=F(37,4)
assert sum(logbound**n/factorial(n) for n in range(40)) > R/ell

# Sup bound: integrate after mean subtraction up to ell (factor 2),
# absolutely from ell to R (factor log(R/ell)), and by Cauchy-Schwarz
# outside R (factor 1/3 in the normalized L² norm).
# Seminorm bound: for separation h, split each convolution at r=z*h.
# Two mean-subtracted near parts cost 4 sqrt(6) sqrt(z) [Z] sqrt(h).
# The directional derivative of the truncated far kernel has a boundary
# cost sqrt(6) E|n.e|=sqrt(6)/2. Away from the boundary the squared
# angular Frobenius norm of its derivative is 18+36(n.e)^2, whose mean
# is 30. Subtract Z at the evaluation point: the derivative kernel has
# integral zero. Radial integration costs 2/sqrt(z*h).
z=F(5,4)
Csemi=contact+4*K*root_up(z)+(2*root_up(F(30))+K/2)*root_up(1/z)

# For the coefficient convolution with scalar size Y, the divergence
# quadratic term has pointwise bilinear norm <=1 (polarization of e2).
# The row-cross curl term has norm <=1 and weights i/(i+j), averaging
# to 1/2 in the scalar convolution. Their joint Euclidean bound is
# sqrt(5)/2. Products cost twice as much in the seminorm but not in
# sup or normalized L². The polarized determinant costs <=1/sqrt(6):
# Cauchy-Schwarz on the six products of row lengths; their squared sum
# is bounded by the product of the three squared Frobenius norms.
def hodge_product(k):
    return max(1,contact+K*(2*k+logbound+F(1,3)),k*Csemi)
a=root_up(F(5,4))*hodge_product(2)
b=root_up(F(1,6))*hodge_product(3)
# Coefficientwise majorant y = G*t + a*y² + b*y³.
rho,Y=max(((y-a*y*y-b*y**3)/G,y)
          for j in range(1,2001) for y in [F(j,100000)])
inv=-(-rho.denominator//rho.numerator)
rho=F(1,inv)
assert G*rho+a*Y**2+b*Y**3<=Y<1
print("C_1/2, a, b (upward, 1/1000 units):",
      *[-(-v.numerator*1000//v.denominator) for v in (Csemi,a,b)])
print("full-space Lagrangian radius >=",rho,"; sum of gradient norms <=",Y)

# |J_n| <= ||grad xi_n||inf. On any strictly interior strip the series
# can be differentiated in time, and ||grad xi||inf<1 ensures inverse
# flow control. Match J_0,...,J_3 to the affine ones, and use the full
# quartic enclosure, including vacuum and infinite exterior (turn 8).
lo,hi=76512766,81591414
t=F(3,4)*rho
tail=Y*(t/rho)**5
upper=hi*t**4+t**5/(1-t)+tail
lower=lo*t**4+t**5/(1-t)-tail
def updec(v,q):
    return F(-(-v.numerator*q//v.denominator),q)
print("interior step",t,"; signed-loss enclosure on [0,step]:",
      -updec(tail,10**9),updec(upper,10**9))
assert upper < F(1,2)

# Quantify where the full quartic forces positive signed loss despite
# an arbitrary allowed analytic tail. This is not a claim that the
# fourth-order polynomial approximates the solution at t=3/5.
pos=min(t,F(lo,2)*rho**5/Y)
k=0
while F(1,10**k)>pos: k+=1
print("loss >=",F(lo,2),"*t^4 for 0 <= t <= 10^-"+str(k))
```
