```python
from fractions import Fraction as F

# Transfer the unrestricted split exclusion to unequal, nonorthogonal rails
# with drifting slice centers. This also allows the old vertex NOT to lie
# on the split segment: take the reference origin on the new segment and
# test the rail conditions there instead of at the old vertex.
#
# In reference simplex coordinates set t=y+z, xi=2*x+t-1, eta=2*y-t.
# In physical coordinates the point is
#       E/2 + t*M + (xi*E+eta*Fv)/2,
# where E is the split-vertex rail, Fv the opposite rail, and M joins
# rail midpoints. The height component of M normal to the rails is H>0.
# Write b=|Fv|sin(angle(E,Fv))/2, b1=|E|sin(angle)/2. Assume
#   |E|>=|Fv|,  |cos(angle)|<=eps,  |M_horizontal|<=eps*b,
#   |M|<=b.
# The split endpoints have reference coordinates in [-d,d]^3, with
# 0 on their segment. No restrictions whatsoever on covering cylinders.
#
# Use the chord kernel of the physical ball centered at (E+M)/2 with
# radius b/2. At t, writing s=t-1/2, the disk radius rho satisfies
#   rho/b=sqrt(1/4-(H/b)^2*s^2).
# The seed contains the parallelogram |b1*xi|<=b*(1-t), |b*eta|<=b*t.
# These coordinates are signed distances to lines parallel to Fv and E,
# measured from the moving center. In either normal direction the center
# moves by at most k*|s|, k=|M_horizontal|. The whole disk lies inside
# the broader strip since rho+k|s|<=b*(1/2+|s|). It spans the narrower
# strip because rho>=b*(1/2-|s|)+k*|s|: concavity on each half interval
# reduces this to s=0 and |s|=1/2, the latter using H^2+k^2<=b^2.
# Integrating the complete arcsine chords parallel to the broad strip
# therefore gives old mass at least b*H/2, despite the angle and drift.
#
# For the negative-y wing use y=-w*D, D=its depth; reflect eta for z.
# As before x ranges from w*v_x to 1-t-w*(1-h-v_x), h=v_y+v_z<=d,
# when w*h<=t. In the disk let Y' be signed distance perpendicular to E
# from its fixed center, and X' the analogous distance perpendicular to Fv.
# Then |Y'|/b <= t+2*d+eps/2. For l<=t<=u the checks below ensure that
# the chord exists for all 0<=w<=1. Parameterizing the chord by theta:
#  X'/b = c*Y'/b + sin(angle)*sqrt(rho^2-Y'^2)/b*cos(theta), |c|<=eps.
# Subtract at most eps/2 of center drift and divide by b1/b>=1. Thus
#  -1/2-eps <= xi <= eps + max(cos(theta),0)/2.
# The lower x constraint always holds. The upper one holds for all w up
# to (1-t-eps-max(cos(theta),0)/2)/(2*(1+3*d)), a number in [0,1].
# The mass element is 2*b*H*D*dw*dt*dtheta/pi. The two negative wings
# are disjoint at t>0 and disjoint from the seed. Consequently their
# combined gain is >= b*H*(D_y+D_z) times the rational gain below.
#
# As an independent shadow upper bound use dvec=(1,r*D_y,r*D_z);
# both endpoints project into the triangle of the three unsplit vertices
# as in turn 8. Write S=D_y+D_z and L for the physical linear map.
# |L dvec|>=|E|*(1+(.5-eps)*r*S), by taking its E component:
# L e2 and L e3 are E/2+M+/-Fv/2, and each component along E is at
# least |E|*(.5-eps). Since |det L|/(2*|E|)=b*H,
# A_min/(b*H) <= (1+r*S)/(1+(.5-eps)*r*S)
#              <= 1+(.5+eps)*r*S. This costs no constant-order error.
def check(d,eps,l,u):
    r=1/(1-3*d)
    assert 2*d*(1+r*d)<=1 and 1+3*r*d==r
    assert l>=d and 0<l<u<F(1,2)
    # rho^2/b^2 >= t*(1-t); quadratic difference below is concave.
    assert min(t*(1-t)-(t+2*d+eps/2)**2 for t in (l,u))>0
    assert 1-u-2*d>=F(1,2)+eps
    assert 1-u-eps-F(1,2)>=0
    # Mean of max(cos(theta),0) on [0,pi] is 1/pi < 1/3.
    gain=(u-l)*(1-(u+l)/2-eps-F(1,6))/(1+3*d)
    need=(F(1,2)+eps)*r/2
    return gain,gain-need

for d,eps,l,u in [(F(1,500),F(1,100),F(1,100),F(12,25)),
                  (F(1,250),F(1,100),F(1,100),F(12,25)),
                  (F(1,150),F(1,100),F(1,100),F(19,40)),
                  (F(1,100),F(1,200),F(1,100),F(19,40))]:
    gain,margin=check(d,eps,l,u)
    print("radius/angle-and-drift tolerance",d,eps,"interval",l,u,
          "kernel gain per b*H*S",gain,"excess over half minimum shadow",margin)
    assert margin>0
```
