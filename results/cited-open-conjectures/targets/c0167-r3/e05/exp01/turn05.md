```python
from fractions import Fraction as Fr
import sympy as S

# Effective tail certificate for the ENTIRE clique-augmented family.
# Allow any private-leaf matching, including edges on the same side.
# Discard matching edges already internal to the clique. Let c>=2 be
# the clique size, i the number of matching edges disjoint from it,
# p the number of remaining matching edges INCLUDING those i, and q=c+i.
# Then p<=q and at most 2q private leaves have changed degree.
#
# Before adding any hub edge, clique or matching, let x>=y be the two
# hub degrees and s the number of shared leaves. Write R0 for this
# base graph's Randic index, sigma for its spectral radius, F0=R0^2-T0.
# Turn 3 gives F0>=0 for s>0. If s=0, F0=2*sqrt(x*y)-2*y>=0,
# including y=0 (one isolated hub at this intermediate stage).
# Also R0>=sigma>=sqrt(x): sigma*R0>=m0 and sigma^2<=m0 by bipartiteness.
#
# Let F=R^2-T in the final connected graph. Its hub-to-leaf block B
# is unchanged and ||B||=sigma. Compression to the top left/right
# singular vectors gives spectral spread >=2*sigma. Perron gives L+l>=0.
# Hence (L+1)^2+(l+1)^2 >= 2*sigma^2+2, the base value.
#
# Alternatively, delete the clique vertices. This decreases BB^t by a
# diagonal matrix <=cI; the hub edge and surviving matching have joint
# operator norm <=1. Interlacing gives l<=1-sqrt(max(0,sigma^2-c)),
# so (l+1)^2>=sigma^2-c-4*sigma. Also (L+1)^2>=c^2 from the clique.
# Subtracting the added trace c(c-1)+2p+2h, h in {0,1}, gives
# F >= F0 + R^2-R0^2 - min(c(c-1), sigma^2+4*sigma+2) - 2q-2.
#
# The clique and i disjoint matching edges contribute at least
# c(c-1)/(2(c+1))+i/2 = q/2-c/(c+1) >= b=q/2-q/(q+1).
# The optional hub edge costs <=1 in old incidence weights. On each
# side with k affected leaves and base hub degree d, their total loss
# is <=k/sqrt(d)<=sqrt(k); the two sides together cost <=2sqrt(q).
# Thus R>=R0+g where g=q/2-2sqrt(q)-2.

z = S.symbols("z", nonnegative=True)
q = (26+z)**2
g = q/2-2*(26+z)-2
target = S.Rational(16,25)
# For 0<=R0<=q, use sigma<=R0 in the second branch of the minimum.
# The resulting quadratic in R0 is concave, so check only 0 and q.
# For R0>=q, use the first branch <=q^2; its lower bound increases
# from R0=q and there is stronger than the endpoint checked below.
for name,expr in (
    ("g",g),
    ("F-16/25, endpoint 0",g**2-2*q-4-target),
    ("F-16/25, endpoint q",(g+q)**2-2*q**2-6*q-4-target),
):
    coef=S.Poly(expr,z).all_coeffs()
    assert min(coef)>0
    print(name, "coefficients in descending powers of sqrt(q)-26:",coef)
print("All q>=676 certified above 16/25.")

# For 2<=q<=675 choose a cut w individually. If y>=w^2, total hub
# incidence loss is <=(2q+1)/w and R0>=sqrt(x). The spread bound gives
# F>=2*sqrt(x)*(b-(2q+1)/w)-q(q-1)-2q-2 when the parenthesis is positive.
#
# If y<w^2, keep only the large hub and the new leaf-edge contribution b.
# The large hub contributes >=sqrt(x)-(s/3+2q+1)/sqrt(x):
# a shared leaf loses (1-1/sqrt(2))/sqrt(x), the hub edge costs
# <=1/(2sqrt(x)), and changed private leaves cost <=2q/sqrt(x).
# Using 2*sigma^2>=2x in the spread bound and
# R^2>=x+2*sqrt(x)*(R-sqrt(x)) now gives
# F>=2*b*sqrt(x)-3*y-q(q-1)-6q-4 (discarding the positive s/3).
target=Fr(16,25)
bounds=[]
for q in range(2,676):
    b=Fr(q*(q-1),2*(q+1))
    candidates=[]
    for w in range(2,257):
        gain=b-Fr(2*q+1,w)
        if gain<=0:
            continue
        big=(q*(q-1)+2*q+2+target)/(2*gain)
        small=(3*(w*w-1)+q*(q-1)+6*q+4+target)/(2*b)
        bound=max(big,small)
        M=bound.numerator//bound.denominator+1
        assert 2*M*gain-q*(q-1)-2*q-2>target
        assert 2*M*b-3*(w*w-1)-q*(q-1)-6*q-4>target
        candidates.append((M,w))
    M,w=min(candidates)
    bounds.append((M,q,w))
M=max(v[0] for v in bounds)
print("Worst (sqrt(x) cutoff, q, y split sqrt):",[v for v in bounds if v[0]==M])
print("Any clique-family F<=16/25 requires q<=675 and x<",M*M)
print("Selected (sqrt(x) cutoff, q, y split sqrt):",
      [v for v in bounds if v[1] in (2,3,4,8,16,32,64,128,256,512,675)])
```
