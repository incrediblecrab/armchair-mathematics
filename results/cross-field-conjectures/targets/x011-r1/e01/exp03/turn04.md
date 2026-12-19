```python
from itertools import product, combinations, combinations_with_replacement
from fractions import Fraction as F
from collections import Counter
from math import ceil, sqrt

# n=4. Cover the ENTIRE decoder sphere by convexity, rather than testing
# a grid of decoder axes. The weak marginal is enlarged to the ellipsoid
# (sqrt(q),sqrt(1-q),sqrt(1-q)). Certify intervals of q for all azimuths.
D, L = 1 << 28, 1 << 30
signs = [(1,)+s for s in product((-1,1), repeat=3)]
pairs = list(combinations(range(4),2))
cross = [[s[i]*s[j] for s in signs] for i,j in pairs]
W = len(signs)
target = 3*W*L*D*D   # 2 * beta_4 * W * L * D^2

def vertices(ts):
    # Intersections of adjacent unit-circle supporting lines, parametrized
    # by tan(theta/2). Reflect and rotate the polygon about its long axis.
    # Rounding both cylinder radii OUT preserves containment in the hull.
    return [(ceil(D*(1-t*u)/(1+t*u)),ceil(D*(t+u)/(1+t*u)))
            for t,u in zip(ts,ts[1:])]

def data(v):
    a,b=zip(*v)
    X=[sum(si*ai for si,ai in zip(s,a))**2 for s in signs]
    B=sum(bi*bi for bi in b)
    C=sum(b)**2
    P=[2*b[i]*b[j] for i,j in pairs]
    return X,B,C,P

def tangent(X,B,C,P,q,mode):
    # Floats ONLY choose positive rational tangent multipliers. Every
    # upper bound and every comparison below uses integers.
    x=[q*z/(D*D) for z in X]
    base=(1-q)*B/(D*D)
    cap=(1-q)*C/(D*D)
    if mode==0:
        lo,hi=min(x),max(x)+cap
        for _ in range(32):
            h=(lo+hi)/2
            if sum(min(cap,max(0.,h-z)) for z in x)<W*base: lo=h
            else: hi=h
        est=[z+min(cap,max(0.,hi-z)) for z in x]
    else:
        est=[z+base for z in x]
    c=[max(1,round(L/sqrt(max(1.e-24,z)))) for z in est]
    inv=sum((L*L+ci-1)//ci for ci in c)
    # Y_s = ||sum s_i b_i v_i||^2 has mean B, is bounded by C, and
    # its six off-diagonal Gram entries have modulus at most b_i b_j.
    budget=W*B
    box=0
    for ci in sorted(c,reverse=True):
        take=min(budget,C)
        box+=take*ci
        budget-=take
    assert budget==0
    gram=B*sum(c)+sum(p*abs(sum(ci*e for ci,e in zip(c,row)))
                       for p,row in zip(P,cross))
    U=min(box,gram)
    A=sum(ci*z for ci,z in zip(c,X))
    return inv*D*D+U, A-U

def prove(dat,l,r,d,depth=0):
    X,B,C,P=dat
    # The tangent majorant is affine in q, so endpoints certify the
    # closed interval. No extrapolation from sampled q values.
    mom=sum(X)
    if all(4*(j*mom+(d-j)*W*B)<=9*d*W*D*D for j in (l,r)):
        return True
    j,dd=l+r,2*d
    midok=False
    for mode in (0,1):
        H,K=tangent(X,B,C,P,j/dd,mode)
        if max(d*H+l*K,d*H+r*K)<=d*target:
            return True
        midok |= dd*H+j*K<=dd*target
    if not midok or depth==8:
        return False
    return (prove(dat,2*l,j,dd,depth+1) and
            prove(dat,j,2*r,dd,depth+1))

# Start with a coarse circumscribed polygon. Refine only unresolved
# products of meridional arcs. Convexity separately in each of the four
# decoder vectors justifies the use of cylinder vertices. More precisely,
# each arc BETWEEN two consecutive contact points lies in the coordinatewise
# downward hull of the corner AND its two contact points (not the corner
# alone). The following uses the simpler rectangular outer cover of each
# arc: x <= x(left contact), b <= b(right contact). Signs of longitudinal
# components can be folded independently since all azimuths are allowed.
def corner(t,u):
    return (ceil(D*(1-t*t)/(1+t*t)),ceil(D*2*u/(1+u*u)))

# The polygon approach at the root is more efficient: a fixed azimuthal
# half-meridian lies in the convex hull of all its tangent intersections
# and their coordinate reflections. Thus all unordered vertex quadruples
# suffice globally. At higher resolution recompute the full hull.
for N in (4,8,12,16):
    ts=sorted(set([F(j,N) for j in range(N+1)]
                  + [F(1,2**i) for i in range(3,10)]))
    vs=vertices(ts)
    qs=[(2**j-2,2**j-1,2**j) for j in range(2,10)]
    counts=Counter()
    first={}
    total=0
    for ids in combinations_with_replacement(range(len(vs)),4):
        total+=1
        dat=data([vs[i] for i in ids])
        for z,(l,r,d) in enumerate(qs):
            if not prove(dat,l,r,d):
                counts[z]+=1
                if z not in first: first[z]=ids
    print("N",N,"vertices",len(vs),"unordered quadruples",total,
          "uncertified per q interval",
          [(str(F(r,d)),counts[z]) for z,(l,r,d) in enumerate(qs)],
          "first unresolved",first,flush=True)
    if not counts: break
```
