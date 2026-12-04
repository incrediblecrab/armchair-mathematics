```python
from math import comb
from functools import cache
import sympy as S

# Scaled time s=U*lambda*t, viscosity 0<=eta=nu*lambda/U<=1.
# Inverse Fourier convention u(x)=integral exp(i*x*xi)*uhat(xi) dxi.
# Six packets of width eps<=1, common nonnegative bump phi of mass 1.
# X(g)=max(||g||_1, eps^(3/2)*||g||_2/||phi||_2) on Fourier profiles.
# X(|g|*|h|)<=X(g)*X(h) by Young; Leray and band cutoffs are contractions.
R,M=6,9  # support radius; X(vhat)<=6*sqrt(2)<9
s0=S.Rational(1,16*R*M)

# Degree-n mild Picard term lives in |xi|<=nR. The divergence costs nR,
# time integration costs 1/(n-1). Thus its X bound is
# M*(R*M*s)^(n-1)*c[n], c[1]=1, c[n]=n/(n-1)*sum(c[i]*c[n-i]).
# Since n/(n-1)<=2, c[n]<=2^(n-1)*Catalan[n-1]<=8^(n-1).
# Hence on [0,s0] the n-th term is bounded by M*2^(1-n).
x=S.symbols("x")
def moment_sum(k):
    g=1/(1-x)
    for _ in range(k):
        g=S.factor(g+x*S.diff(g,x))
    return g.subs(x,S.Rational(1,2)) # sum_{n>=1} n^k * 2^(1-n)

@cache
def T(a,k):
    # Bound X(|xi|^k * Fourier[d_s^a u]); same for truncated evolution.
    if a==0: return M*R**k*moment_sum(k)
    # Differentiate eta*Delta u + B(u,u). Leray divergence costs |xi|;
    # expand (|zeta|+|xi-zeta|)^(k+1) and the time Leibniz rule.
    return T(a-1,k+2)+sum(comb(a-1,j)*comb(k+1,i)*T(j,i)*T(a-1-j,k+1-i)
                           for j in range(a) for i in range(k+2))

# Energy normalization eps^3/||phi||_2^2 applied to Fourier energies.
# Absolute bounds for E'', E''' where E=||Lambda^(1/2)u||_2^2 in
# that normalization. Also hold for Ju since J commutes with Lambda.
E2=2*(T(1,1)*T(1,0)+T(0,1)*T(2,0))
E3=2*(3*T(1,1)*T(2,0)+T(0,1)*T(3,0))
print("common normalized time interval [0,",s0,"]")
print("base frequency moments", [T(0,k) for k in range(7)])
print("individual |E''| <=", E2)
print("individual |E'''| <=", E3)
print("full-minus-truncated |(difference)'''| <=", 2*E3)
```
