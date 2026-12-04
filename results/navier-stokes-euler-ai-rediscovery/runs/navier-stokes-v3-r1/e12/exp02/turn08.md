```python
import sympy as sp

# A test on the positively oriented part of the Poisson-lifted overlap.
# At fixed time write H=(a,b), H_s=P_s H, P_s=exp(-s|D|), and set
# F(s,x)=[-a_s.strain(U_s)b_s]_+/|H_s|^2 (zero at a zero denominator).
# Turn 7 gives S <= 4 integral F |H_s|^2. The exact trace kernel for
# H -> P_s H from boundary dot-H^(1/2) is P_(s+t)|D|^-1, not the
# singular four-dimensional Newton kernel at (x,s)-(y,t).

k,r,s,t,m,R,L,eta,d = sp.symbols("k r s t m R L eta d", positive=True)
pi=sp.pi
kernel=sp.integrate(sp.exp(-(s+t)*k)*sp.sin(k*r),(k,0,sp.oo))/(2*pi**2*r)
assert sp.simplify(kernel-1/(2*pi**2*(r**2+(s+t)**2)))==0

# For any nonnegative measure mu=F dx ds, suppose mu(0<t<R) <= m R^2
# for all R. Weighted Schur on L2(mu) with weight 1/s:
# majorize |x-y| by zero in the kernel; w(t)=1/(t*(s+t)^2) decreases.
# Layer cake (equivalently integration by parts) bounds integral w dmu
# by integral (-w') m t² dt. This sums *all* lift heights at once.
w=1/(t*(s+t)**2)
schur=sp.simplify(s/(2*pi**2)*sp.integrate(-sp.diff(w,t)*m*t**2,(t,0,sp.oo)))
assert schur==m/pi**2

# Sharp for general measures, approached on a single vertical line with
# dmu=2m s ds: truncate the Schur weight to 1<s<L. Integrating out t
# in the Rayleigh numerator leaves 1/(s+1)-1/(s+L).
num=(2*m)**2/(2*pi**2)*sp.integrate(1/(s+1)-1/(s+L),(s,1,L))
den=2*m*sp.log(L)
assert sp.simplify(sp.limit(num/den,L,sp.oo)-schur)==0
print("sharp squared trace bound / D:",schur)
print("sufficient subviscous mass threshold (nu=1):",pi**2/4)

# Scalar model: F=d/s^2 for |x|<eta*s, 0<s<1. Ordinary unweighted
# Schur at the vertex has a logarithmic divergence. The weighted test
# permits this geometry on arbitrarily many scales if d*eta^3 is small.
mass=sp.integrate(d/s**2*(4*pi/3)*(eta*s)**3,(s,0,R))
vertex_layer=sp.integrate(4*pi*r**2*d/s**2/(2*pi**2*(s**2+r**2)),(r,0,eta*s))
assert sp.simplify(mass/R**2-2*pi*d*eta**3/3)==0
assert sp.simplify(s*vertex_layer-2*d*(eta-sp.atan(eta))/pi)==0
print("cone: fraction of D charged to S at most",sp.simplify(4*mass/(pi**2*R**2)))
print("unweighted vertex potential per log-height:",sp.simplify(s*vertex_layer))
```
