```python
from fractions import Fraction as F
from math import isqrt, ceil, floor

# Continuous exclusion for independently trimmed rails, including disconnected
# repair bases in arbitrary directions. No assignment of whole wings is assumed.
#
# Split 0 into v_-,v_+ in [-d,d]^3 with 0 in their segment; retain the
# other vertices e1,e2,e3. Use the regular metric G=I+11^T. Physical coords
# are (X,Y,t)=(b(2x+t-1),b(2y-t),y+z), b=1/sqrt(2).
# The old tetrahedron has |X|<=b(1-t), |Y|<=bt. Keep its X-axis cylinder
# for 0<=t<=a, and its Y-axis cylinder for c<=t<=1, with independent
# 0<=a<=1/2<=c<=2/3. Their cost is b*(a^2+(1-c)^2).
#
# Take the ball of radius 3/8 centered at (0,0,3/8); its chord kernel is
# 1/(pi*sqrt((3/8)^2-|point-center|^2)) inside, zero outside. Every line
# integral is <=1. Restricting this kernel to any missed set gives a lower
# bound on the total area of ALL repairs by Fubini. At height t its disk
# radius squared is t*(3/4-t). For 0<=t<=2/3 the disk fits inside the
# broader side of the old rectangle and spans its narrower side: subtracting
# b^2*t^2 gives (3/2)*t*(1/2-t), and subtracting b^2*(1-t)^2 gives
# (t-1/2)*(1-3*t/2). Integration along broad-side chords therefore gives
# slice mass exactly 2*b*min(t,1-t). The missed OLD slab a<t<c brings
# the lower bound (kept + repairs) up to b/2 without spending any wing mass.
#
# For each excursion i=y,z of positive depth D_i, let v attain that depth.
# Use the new tetrahedron conv(v,0,e1,e_other), where e_other=e3 for i=y
# and e2 for i=z. At t>0 the negative-y and negative-z wings are disjoint.
# At t<1/2 neither kept cylinder covers their interiors. For the y-wing
# put y=-w*D_y, 0<w<1. The tetrahedron's remaining constraints are
# t>=w*h and w*v_x <= x <= 1-t-w*(1-h-v_x), h=v_y+v_z <= d.
# For the z-wing reflect Y. The kernel chord at this t,w has
# X/b = q_w*cos(theta), q_w^2=Q(t)-(4*w*D_y)*(t+w*D_y),
# Q(t)=3*t/2-3*t^2. The mass element is 2*b*D_y*dw*dt*dtheta/pi for
# theta in (0,pi), by the arcsine substitution. Below, [l,u] is a
# certified height interval on which all these chords exist for 0<=w<=1.
#
# If q=sqrt(Q(t)), q_- = sqrt(Q(t)-4*d*(t+d)), then
# q_w*cos(theta) <= B(theta) := q*cos(theta) for nonnegative cosines,
#                               q_-*cos(theta) for negative cosines.
# Its average is (q-q_-)/pi. All
#   0 <= w <= (1-t-B(theta))/(2*(1+3*d))
# satisfy the upper x constraint. The lower x constraint holds even at
# w=1, since q<=1-t-2*d: (1-t)^2-Q(t)=4*(t-7/16)^2+15/64.
# Thus the wing yields >= b*D_y/(1+3*d)*int(1-t-(q-q_-)/pi) dt.
# This uses the SAME spatial kernel as the old slab, on disjoint sets.
#
# Independently cap the minimum shadow by projecting along (1,r*D_y,r*D_z)
# with r=1/(1-3*d), as in turn 8. The images of e1,e2,e3 span the entire
# shadow: for a split endpoint v its first triangular side inequality is
# r*D_y+(1+r*D_z)*v_y-r*D_y*(v_x+v_z)>=0; interchange y,z for the second.
# The last inequality follows from 2*d*(1+r*d)<=1. With S=D_y+D_z,
# A_min/b <= sqrt(2)*(1+r*S)/norm_G(1,r*D_y,r*D_z) <= 1+r*S/2,
# because the norm squared is >=2*(1+r*S/2)^2. It suffices to beat r/4
# in the wing integral. All numerical comparisons below are rational.

def Q(t):
    return 3*t/2-3*t*t

def sqrt_bounds(x):
    assert x>=0
    m=10**8
    n=isqrt(x.numerator*m*m//x.denominator)
    return F(n,m),F(n+1,m)

def certificate(d,n=256):
    r=1/(1-3*d)
    assert 4*d<=F(15,64) and 2*d*(1+r*d)<=1
    total=F(0);first=last=None;count=0
    for j in range(ceil(d*n),n//2):
        l,u=F(j,n),F(j+1,n)
        low=min(Q(l),Q(u))  # concave quadratic
        loss=4*d*(u+d)
        if low<=loss:continue
        # sqrt(Q)-sqrt(Q-loss) = loss/(sqrt(Q)+sqrt(Q-loss)).
        # Round upwards to multiples of 1e-6 to keep the final certificate small.
        denom=sqrt_bounds(low)[0]+sqrt_bounds(low-loss)[0]
        err=F(ceil(10**6*loss/(3*denom)),10**6)  # pi > 3
        assert err*3*denom>=loss and 1-u>err
        total+=(u-l)*(1-(l+u)/2-err)
        count+=1
        if first is None:first=l
        last=u
    gain=total/(1+3*d)
    return gain,gain-r/4,(count,first,last)

for d in [F(1,k) for k in (64,48,40,36,32,31,30,29,28,27,26,25,24)]:
    gain,margin,intervals=certificate(d)
    print("radius",d,"wing lower per b*S",gain,"excess over half-min per b*S",
          margin,float(margin),"certified height bins",intervals)

# A short hand-checkable single interval, with no tabulation, for d=1/40.
d=F(1,40); l=d; u=F(9,20)
assert min(Q(t)-4*d*(t+d) for t in (l,u))>0  # also concave
assert 4*d*(u+d)<F(7,32)**2  # (q-q_-)/pi <= sqrt(loss)/3
simple=(u-l)*(1-(u+l)/2-F(7,96))/(1+3*d)
margin=simple-1/(4*(1-3*d))
assert margin>0
print("single-interval certificate at 1/40:",simple,"strict excess",margin)
```
