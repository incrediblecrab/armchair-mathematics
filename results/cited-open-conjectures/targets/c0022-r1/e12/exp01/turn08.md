```python
from fractions import Fraction as F
from collections import Counter
import sympy as S

# Transfer a single exact local-parameter test to unbounded diameters.
# If d>=14 and r>=39*d^2/(196*(d-1)), only j=2 can beat d.
# Its winning (x=u1,y=u2) region is contained in the d=14,r=3 region.
d,h,y=S.symbols("d h y")
Y0=S.Rational(10,49)
r0=39*d**2/(196*(d-1))
def xmin(d,r,y):
    return ((r-1)*(2*d-3)+(d-1)**2*y)/(d-2)**2
gap=S.factor(xmin(d,r0,y)-xmin(S.Integer(14),3,y))
print("Nesting certificate for d>=14: minimum gap at y=10/49:",
      S.factor(gap.subs(y,Y0)),"; coefficient of y:",S.factor(S.diff(gap,y)))
print("j>=3 cutoff, (3*(2d-3)*r0-d^2)/d^2:",
      S.factor((3*(2*d-3)*r0-d**2)/d**2))
assert S.factor(gap.subs(y,Y0))==S.Rational(3,196)*(d-14)/(d-1) or \
       S.factor(gap.subs(y,Y0)/(d-14)*(d-1))>0
assert S.Poly(S.cancel(-S.diff(gap,y)*(d-2)**2).subs(d,h+14),h).all_coeffs()[0]>0

# Common treatment of odd and even covers, including d=11,12,13.
# Recurrence at 2 and 3, with b2>=c2 and u4>0, implies
# y > C + C^2*y, C=c2/k: indeed k*x*y >= c2*x+b2*u3 and
# k*x*u3>c3*y. Hence C>=1/5 would imply y>5/24>10/49.
print("No-claw bound: 5/24 - 10/49 =",F(5,24)-F(10,49))

# If a local graph DOES contain three independent vertices, writing
# A=(a1+1)/k, C=c2/k, its three closed neighborhoods give
# C>=A-1/3+1/k. Verify that every winning parameter then satisfies
#   a1+1>5(c2-1),  k<4(a1+1)-6(c2-1),
#   a1+2-2(c2-1)>=5,  2(a1+1)<k.                      (*)
# Use the actual region and necessary R_floor(d/2)>=0 for d=11..14;
# the d=14 test is inherited at every d>=14 in the nesting certificate.
def ceilq(a,b):
    return -((-a)//b)

def impossible(xhi,yhi,xlo,B,C,m):
    if B<=0 or yhi<=C:
        return True
    R=min(F(1),yhi/xlo)
    for i in range(2,m):
        R=1-((1-xhi)+C*(1/R-1))/B
        if R<0 or (R==0 and i+1<m):
            return True
    return False

def constants(d):
    I,J=(d-2)**2,(d-1)**2
    return I,J,F(3*I-2*d*d,d*d)

def large(d,K):
    I,J,Y=constants(d)
    m=d//2
    def low(y):
        return (2*(J-I)+J*y)/I
    tally=Counter()
    left=[]
    def visit(yl,yh,wl,wh,dep):
        xl=low(yl)+(1-low(yl))*wl
        xh=low(yh)+(1-low(yh))*wh
        assert xl>yh
        Z=F(1,K)
        # B=b1/k=(1-x)(x+1/k)/(x-y).
        B=min(F(1),(1-xl)*(xl+Z)/(xl-yh))
        Amin=1-B
        Amax=1-(1-xh)*xh/(xh-yl)
        claw=max(F(0),Amin-F(1,3))
        bad=min(Amin/5,(4*Amin-1)/6,(Amin-Z)/2)
        if 2*Amax>=1: bad=F(0)
        if impossible(xh,yh,xl,B,max(claw,bad),m):
            tally[dep]+=1
            return
        if dep>=9:
            left.append((yl,yh,wl,wh))
            return
        ym,wm=(yl+yh)/2,(wl+wh)/2
        for u,v in ((yl,ym),(ym,yh)):
            for s,t in ((wl,wm),(wm,wh)):
                visit(u,v,s,t,dep+1)
    visit(F(0),Y,F(0),F(1),0)
    return dict(sorted(tally.items())),left

def finite(k,a,c,d):
    I,J,Y=constants(d)
    b=k-a-1
    B,C=F(b,k),F(c,k)
    def val(x):
        return (k*x*x-a*x-1)/b
    stack=[(F(2*(J-I),I),F(1),0)]
    while stack:
        l,h,dep=stack.pop()
        yl=max(F(0),val(l))
        yh=min(Y,val(h),(I*h-2*(J-I))/J)
        if yh<=yl or impossible(h,yh,l,B,C,d//2):
            continue
        if dep==24: return l,h
        mid=(l+h)/2
        stack.extend([(mid,h,dep+1),(l,mid,dep+1)])
    return None

K=128
for dd in range(11,15):
    tally,left=large(dd,K)
    I,J,Y=constants(dd)
    trials=0
    rem=[]
    for k in range(2,K):
        for a in range(k-1):
            fail=min(1+ceilq(a+1,5),1+ceilq(4*(a+1)-k,6),ceilq(a,2))
            if 2*(a+1)>=k: fail=1
            c=max(1,fail,ceilq(3*a+6-k,3))
            if c>=k*Y: continue
            trials+=1
            if finite(k,a,c,dd) is None: continue
            for cc in range(c,ceilq(k*Y.numerator,Y.denominator)):
                if k*(k-a-1)%cc==0 and finite(k,a,cc,dd) is not None:
                    rem.append((k,a,cc))
    print("d, large-k subdivision leaves by depth, unresolved boxes,"
          " small-k pairs, remaining integral triples:",
          dd,tally,len(left),trials,rem[:30],flush=True)

# Structural contradiction if (*) holds:
# Independent sets in a local graph have size <=3 by the second
# inequality and inclusion-exclusion. Every maximal one has size 3
# since 2(a1+1)<k. For an edge x~u extend {u} to a maximal local
# independent triple at x. Of the closed local neighbors of u, at
# least a1+1-2(c2-1) meet neither of the other leaves. They form a
# clique (otherwise there is an independent four-set). Hence each
# edge is on a maximal line of size >=L=a1+2-2(c2-1).
# Two such lines sharing an edge share >=2L-(a1+2)>c2 vertices,
# impossible for distinct maximal cliques. At each vertex choose
# one point from each of four putative lines greedily, independent:
# an external point has <=c2 neighbors on a maximal line, including
# the central vertex, whereas L-1>3(c2-1). Thus at most three lines
# pass through each vertex, and 2(a1+1)<k forces exactly three.
# The same lines exist in the quotient since triangles and local
# graphs lift. In each graph A+3I=NN^T, N has <=3v/5 columns.
# Odd fold: both least eigenvalues are -3, violating strict interlacing.
# Even fold: least eigenspace is fiber-constant, yet 2v/5>v/r.
#
# If there is no claw: the local complement is triangle-free, b1-regular
# with 2*a1-k+2<=c2-1, so b1>2k/5. It is bipartite, and its two
# equal parts yield the two unique large lines at each vertex.
# A+2I=NN^T excludes odd folds; every even r>=3 fold has a claw.
print("First diameter outside the improved exclusion for each r:")
for r in (3,4,5,6,7,8,10,20,40,100):
    orig=next(D for D in range(5,10*r) if 4*r*(D-1)<D**2)
    new=next(D for D in range(15,10*r) if 196*r*(D-1)<39*D**2)
    print(r,orig,new)
```
