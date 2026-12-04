```python
from fractions import Fraction as F
from itertools import combinations
from functools import reduce
from math import gcd, lcm, sqrt

# The turn-9 sweep omitted |n|/|cross(b-a,c-a)| in its parallel-side
# coefficient. For the Radon equator, after that correction all three
# side coefficients are exactly 1. Work directly in equator coordinates.
#
# K = conv(Q x {0}, (O,(1-alpha)L), (O,-alpha L)).
# Let R be the sum of the areas of all oblique bases projected onto the
# equator ALONG THEIR AXES, divided by |Q|. On every slice their combined
# footprint has area <= R |Q|, regardless of disconnection. For horizontal
# side-parallel cylinders let S be their summed own-shadow fractions.
# One triangle chord sweep gives sqrt(R)+sqrt(S)>=1:
#  - use chords parallel to side e, parameterized by height l in [0,h]
#    in units of Q's altitude; normalized chord lengths are h-l;
#  - strips parallel to e delete a height set of measure a. Each other
#    strip deletes chord length at most its width divided by the sine of
#    its angle with e. For the other two sides, |e|sin(angle) is EXACTLY
#    Q's width perpendicular to that side. Write b for the sum of these
#    widths divided by the corresponding full widths of Q;
#  - the remaining area is >= 2|Q| int_a^h (h-l-b)_+ dl
#    = |Q|(h-a-b)_+^2 (zero if a>h);
#  - so a+b >= (h-sqrt(R))_+. The slice factor h is uniform on [0,1]
#    under normalized height measure, and S=2*average(a+b).
#
# An oblique axis scaled to vertical component L is D=(v,L). If both
# poles project inside Q, its whole shadow projects exactly to Q, so its
# contribution to R equals its own-shadow fraction. The allowable v form
# a rational polygon F in the two-dimensional slope plane, not a finite
# list of directions. With u_i the barycentric increment of v,
#   -lambda_i(O)/alpha <= u_i <= lambda_i(O)/(1-alpha).
# Thus ALL axes in F together with the three side axes obey half for
# unrestricted Borel bases, in every affine image of this split body.
#
# A uniform strict physical bound survives on smaller polygons: require
# D +/- t*e to be in F for all three full side vectors e. Normalize the
# physical norm so that each vector of doubled brightness L^3 has norm
# <=1 (scale by the physical minimum shadow). This applies to every
# full side, D, and D +/- t*e. If P,H are the maximum scaled norms of
# allowed obliques and sides, parallelogram gives P^2+t^2 H^2<=1.
# Cost/minshadow >= R/P+S/H >= 1/(P+H) by the sweep and Cauchy.
# For t<=2/3, P+H <= 1+sqrt(1-t^2): maximize
# H+sqrt(1-t^2 H^2) on [0,1], where it is increasing.
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def prim(d):
    m=lcm(*(F(x).denominator for x in d))
    a=tuple(int(x*m) for x in d)
    g=reduce(gcd,a,0)
    if not g:return None
    if next(x for x in a if x)<0:g=-g
    return tuple(x//g for x in a)
def n2(d):return dot(d,d)+sum(d)**2
def study(L,p,q,s):
    V=[(0,0,0),(L,0,0),(0,L,0),(p,q,L-s),(p,q,-s)]
    A,B,C,U,J=V
    lam=[F(L-p-q,L),F(p,L),F(q,L)]
    alpha=F(s,L)
    lo=[-w/alpha for w in lam];hi=[w/(1-alpha) for w in lam]
    sides={prim(sub(x,y)) for x,y in combinations(V[:3],2)}
    edges={prim(sub(x,y)) for x,y in combinations(V,2)}
    dirs=set(edges);names={}
    for i,j in combinations(range(5),2):
        names.setdefault(prim(sub(V[i],V[j])),[]).append("ABCUJ"[i]+"ABCUJ"[j])
        for k,r in combinations([u for u in range(5) if u not in (i,j)],2):
            dirs.add(prim(tuple(V[i][a]+V[j][a]-V[k][a]-V[r][a] for a in range(3))))
    fac=[]
    for a,b,c in combinations(V,3):
        h=cross(sub(b,a),sub(c,a));z=[dot(h,sub(v,a)) for v in V]
        if min(z)>=0 or max(z)<=0:fac.append(h)
    assert len(fac)==6
    def br(d):return F(sum(abs(dot(h,d)) for h in fac),2)
    rays={prim(cross(x,y)) for x,y in combinations(fac,2)}-{None}
    m2=min(br(d)**2/n2(d) for d in rays)
    dirs=(dirs|rays)-{None}
    def clearance(d):
        x,y,z=d
        u=[F(-x-y,z),F(x,z),F(y,z)]
        return min(min(v-a,b-v) for v,a,b in zip(u,lo,hi))
    good={d for d in dirs if d[2] and clearance(d)>=0}
    assert good=={d for d in dirs if d[2] and br(d)==L*L*abs(d[2])}
    assert all(br(sub(x,y))==L**3 for x,y in combinations(V[:3],2))
    t=min(lam)/(2*max(alpha,1-alpha))
    sharp={d for d in good if clearance(d)>=t}
    assert (0,0,1) in sharp and t<=F(2,3) and t*t*(1+t*t)<1
    # Rational lower bound: sqrt(1-t^2) <= 1-t^2/2.
    margin=1/(2-t*t/2)
    # With a specified G=I+11^T the same sweep works even beyond F:
    # in units of minimum shadow, R/cost for axis d equals
    # sqrt(m2*n2(d))/(L^2*|d_z|); S/cost is sqrt(2*m2)/L^2.
    # The worst of each may be used independently; the half condition is
    # sqrt(a)+sqrt(b)<=2, checked without floating-point square roots.
    b=2*m2/L**4
    def enough(a,b):
        return 4-a-b>=0 and 4*a*b<=(4-a-b)**2
    reg={d for d in dirs if d[2] and enough(m2*n2(d)/(L**4*d[2]**2),b)}
    print("Radon", (L,p,q,s), "G minimum squared doubled brightness",m2,
          "\n  candidate axes",len(dirs),
          "flat-cone + sides",len(good|sides),
          "certified edges",[x for d in sorted((good|sides)&edges) for x in names[d]],
          "\n  continuum strict subcone t",t,"candidate axes incl sides",len(sharp|sides),
          "uniform physical ratio >=",margin,
          "\n  G-specific enlarged cone + sides",len(reg|sides),
          "remaining edge directions",[x for d in sorted(edges-(reg|sides)) for x in names[d]])
for P in [(12,1,3,2),(9,1,1,1),(8,1,2,3),(12,4,4,6),(40,1,1,1)]:
    study(*P)
```
