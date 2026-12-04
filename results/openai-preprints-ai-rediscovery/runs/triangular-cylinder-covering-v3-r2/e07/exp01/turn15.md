```python
from fractions import Fraction as F
from math import isqrt, ceil

# Remove BOTH retained-cylinder assumptions for flat sharp seeds.
# Put T_b in physical coordinates (X,Y,t) =
# (b*(2*x+t-1), b*(2*y-t), t), t=y+z, with b>=1.
# Use the fixed density 1/(pi*sqrt((b/2)^2-|p-(0,0,1/2)|^2))
# on the open ball, zero outside. Every unit-speed line integrates to
# at most one, so its mass on K bounds EVERY cylinder cover from below.
# Unlike the 3/8-ball, this ball certifies the ENTIRE old seed for all b>=1:
# its squared slice radius divided by b² is 1/4-(t-1/2)^2/b², between
# min(t,1-t)^2 and max(t,1-t)^2 on the WHOLE interval [0,1].
# Broad-side chord integration gives old mass exactly b/2.
#
# Split 0 into two endpoints in [-d,d]^3, keeping 0 on their segment.
# For i=y,z let D_i=max(0,-min_i). Each nonzero excursion supplies a
# tetrahedron conv(v,0,e1,e_other); at t>0 the negative y and negative z
# pieces are mutually disjoint, and disjoint from the old seed.
# For the y-wing set y=-w*D_y, 0<w<1. Then at given (w,t),
# w*h <= t, w*v_x <= x <= 1-t-w*(1-h-v_x), h=v_y+v_z<=d.
# The z-wing follows by reflecting Y. The circular slice has
# X/b=q_w*cos(theta), q_w²=Q_b(t)-4*w*D_y*(t+w*D_y), where
# Q_b=1/4-(t-1/2)^2/b²-t² >= t-2*t² on [0,1/2].
# Arcsine substitution makes the mass element 2*b*D_y/pi dw dt dtheta.
#
# Use only w <= W=3/4. Then t>=W*d ensures w*h<=t.
# q=sqrt(Q_b)<=sqrt(1/4-t²), so t+q<=1/sqrt(2).
# Consequently q<=1-t-2*d for 2*(1-2*d)^2>=1: the lower x cut never binds.
# Set loss=4*W*d*(t+W*d), q_minus=sqrt(Q_b-loss). Define B(theta) to
# be q*cos(theta) for nonnegative cosines, q_minus*cos(theta) otherwise.
# Then X/b<=B(theta), and ALL w from 0 to (1-t-B)/(2*(1+3*d))
# satisfy the upper x constraint. This endpoint lies in [0,3/4],
# since q<=1/2 and t+q<=1. The angular average of B is (q-q_minus)/pi.
# Thus the wing gain per b*D_y is at least the integral of
# (1-t-(q-q_minus)/pi)/(1+3*d) over certified height intervals.
#
# The minimum shadow is at most b*(1+r*S/2), S=D_y+D_z, r=1/(1-3*d):
# project along simplex direction (1,r*D_y,r*D_z). The same triangle
# containment as in turn 8 holds, and its physical area divided by b is
# 2*b*(1+r*S)/sqrt(b²*(2+r*S)^2+b²*r²*(D_y-D_z)^2+r²*S²).
# This upper bound and the mass below use NO assumption on the cover.
def Q(t):
    return t-2*t*t

def sqrtlo(x):
    m=10**9
    return F(isqrt(x.numerator*m*m//x.denominator),m)

def run(d,n):
    W=F(3,4); r=1/(1-3*d)
    assert 2*(1-2*d)**2>=1 and 2*d*(1+r*d)<=1
    val=F(0);count=0
    for j in range(ceil(W*d*n),n//2):
        l,u=F(j,n),F(j+1,n)
        low=min(Q(l),Q(u));loss=4*W*d*(u+W*d)
        if low<=loss:continue
        den=sqrtlo(low)+sqrtlo(low-loss)
        err=F(ceil(10**7*loss/(3*den)),10**7)
        assert err*3*den>=loss and err<=1-u
        val+=(u-l)*(1-(u+l)/2-err)
        count+=1
    gain=val/(1+3*d)
    return gain,gain-r/4,count

for k in (48,40,36,32,31,30,29,28,27,26,25,24):
    gain,margin,count=run(F(1,k),512)
    print("ALL axes, b>=1: split radius",F(1,k),"mass gain per b*S",gain,
          "margin over half shadow",margin,float(margin),"bins",count)

# A short version with no bin computation.
d=F(1,40); W=F(3,4); l=F(1,50); u=F(23,50)
assert l>=W*d
assert min(Q(t)-4*W*d*(t+W*d) for t in (l,u))>0
assert 4*W*d*(u+W*d)<F(19,100)**2   # (q-q_minus)/pi < 19/300
gain=(u-l)*(1-(u+l)/2-F(19,300))/(1+3*d)
margin=gain-1/(4*(1-3*d))
assert margin>0
print("one-interval unrestricted exclusion",gain,"strict excess per b*S",margin)
```
