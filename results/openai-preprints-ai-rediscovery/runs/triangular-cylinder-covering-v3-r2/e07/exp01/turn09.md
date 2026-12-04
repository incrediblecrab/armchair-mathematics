```python
from fractions import Fraction as F
from itertools import combinations
from functools import reduce
from math import gcd, lcm, isqrt, floor
import numpy as np
from scipy.optimize import linprog

# A continuous relaxation for the split-vertex search: no polygonal grid
# restriction on ANY base. Pick a triangle Q in K with slicing normal n.
# At slice height z the body contains a translate of h(z)*Q, where h is
# the piecewise-linear tent from 0 to 1 to 0 between the extreme heights.
# Oblique cylinders occupy at most R*area(Q) in each slice (their bases
# projected along their own axes onto the slice). Horizontal cylinders
# cut strips, possibly disconnected. Slice hQ by chords parallel to a
# chosen side e. Use barycentric height l in [0,h], so chord length in
# units of |e| is h-l. Cylinders parallel to e delete a set of l of
# length a; every other horizontal cylinder deletes at most b_i units
# on EACH remaining chord (strip width / |cross(e,unit_axis)|).
# Rearrangement of the decreasing function (h-l-sum b_i)_+ gives
# uncovered area >= area(Q)*(h-a-sum b_i)_+^2. Consequently the strip
# expenditure at this height is >= (h-sqrt(R))_+. Integration yields
# S >= (1-sqrt(R))_+^2 since the distribution of h in height is uniform.
# Thus R/lambda+S/(1-lambda)>=1 for EVERY lambda in (0,1). Both R and S
# are linear in shadow fractions, with rational coefficients given below.
# For the Radon equator, pole and all three side axes have coefficient 1:
# this already excludes sub-half normalized cost for four arbitrary bases.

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
def lensq(d):return dot(d,d)+sum(d)**2
def sqrtlo(x):
    q=10**10
    return F(isqrt(x.numerator*q*q//x.denominator),q)
def det2(a,b):return a[0]*b[1]-a[1]*b[0]
def hull(S):
    S=sorted(set(S))
    def half(it):
        h=[]
        for p in it:
            while len(h)>1 and det2(sub(h[-1],h[-2]),sub(p,h[-2]))<=0:h.pop()
            h.append(p)
        return h
    return half(S)[:-1]+half(reversed(S))[:-1]

def study(V,tag):
    V=[tuple(map(F,v)) for v in V]
    P=set()
    for a,b,c in combinations(V,3):
        n=cross(sub(b,a),sub(c,a))
        if not any(n):continue
        ss=[dot(n,sub(v,a)) for v in V]
        if min(ss)>=0 or max(ss)<=0:P.add(prim(n+(-dot(n,a),)))
    fac=[]
    for p in P:
        k=max(range(3),key=lambda j:abs(p[j]))
        h=hull(tuple(v[j] for j in range(3) if j!=k) for v in V if dot(p[:3],v)+p[3]==0)
        ar=sum(det2(a,b) for a,b in zip(h,h[1:]+h[:1]))
        fac.append(tuple(F(ar*x,abs(p[k])) for x in p[:3]))
    def br(d):return sum(abs(dot(n,d)) for n in fac)/2
    rays={prim(cross(p,q)) for p,q in combinations(fac,2)}-{None}
    m2=min(br(d)**2/lensq(d) for d in rays)
    di=[]
    def add(d):
        d=prim(d)
        if d and d not in di:di.append(d)
    for i,j in [(3,4),(1,2),(0,2),(0,1)]:add(sub(V[i],V[j]))
    for a,b in combinations(V,2):add(sub(a,b))
    nedge=len(di)
    for i,j in combinations(range(5),2):
        for k,r in combinations([u for u in range(5) if u not in (i,j)],2):
            add(tuple(V[i][t]+V[j][t]-V[k][t]-V[r][t] for t in range(3)))
    for d in sorted(rays):add(d)
    bn=list(map(br,di))
    rel=[sqrtlo(b*b/lensq(d)/m2) for d,b in zip(di,bn)]
    # For each direction plane through two candidate axes, intersect the
    # body with all vertex-height parallel planes. Use every triangle of
    # section vertices and each of its sides as scanning chord direction.
    ns={prim(cross(a,b)) for a,b in combinations(di,2)}-{None}
    pairs=set(); pure=set()
    for n in ns:
        heights=[dot(n,v) for v in V]
        span=max(heights)-min(heights)
        slopes=[dot(n,d) for d in di]
        ranges=sorted(set(heights))
        for level in sorted(set(ranges)|{(a+b)/2 for a,b in zip(ranges,ranges[1:])}):
            pts={v for v,z in zip(V,heights) if z==level}
            for i,j in combinations(range(5),2):
                if (heights[i]-level)*(heights[j]-level)>=0:continue
                t=(level-heights[i])/(heights[j]-heights[i])
                pts.add(tuple(x+t*(y-x) for x,y in zip(V[i],V[j])))
            if len(pts)<3:continue
            k=max(range(3),key=lambda j:abs(n[j]))
            dic={tuple(v[j] for j in range(3) if j!=k):v for v in pts}
            W=[dic[w] for w in hull(dic)]
            for a,b,c in combinations(W,3):
                nn=cross(sub(b,a),sub(c,a))
                if not any(nn):continue
                R=tuple(bd/abs(dot(nn,d)) if s else F(0) for d,bd,s in zip(di,bn,slopes))
                for u,v in [(a,b),(a,c),(b,c)]:
                    e=sub(u,v)
                    S=[]
                    for d,bd,z in zip(di,bn,slopes):
                        if z:S.append(F(0));continue
                        cr=abs(dot(n,cross(e,d)))
                        if cr:S.append(bd*dot(n,n)/(span*cr))
                        else:
                            j=next(j for j in range(3) if d[j])
                            S.append(bd*abs(e[j]/d[j])/span)
                    pairs.add((R,tuple(S)))
    # Strengthen vertex-plane cuts by generic parallel shifts of a test
    # normal: if no cylinder is parallel to Q, its whole triangle must
    # be covered by oblique footprints. Use actual rational triangles.
    for a,b,c in combinations(V,3):
        nn=cross(sub(b,a),sub(c,a))
        if all(dot(nn,d)!=0 for d in di):
            pure.add(tuple(bd/abs(dot(nn,d)) for d,bd in zip(di,bn)))
    print("body",tag,"regular min brightness squared",m2,"axes",len(di),
          "distinct triangle sweep coefficient pairs",len(pairs),flush=True)
    for nd in sorted(set([4,nedge,len(di)])):
        pairs1=list({(r[:nd],s[:nd]) for r,s in pairs})
        # At a given normal all R vectors are proportional; eliminate
        # componentwise dominated constraints before making tangents.
        rr=np.array([r for r,s in pairs1],float)
        ss=np.array([s for r,s in pairs1],float)
        keep=[]
        for mask in np.unique(rr!=0,axis=0):
            ids=np.flatnonzero(np.all((rr!=0)==mask,axis=1))
            for i in ids:
                dom=(np.all(rr[ids]<=rr[i]+1e-12,axis=1)&np.all(ss[ids]<=ss[i]+1e-12,axis=1)
                     &(np.any(rr[ids]<rr[i]-1e-12,axis=1)|np.any(ss[ids]<ss[i]-1e-12,axis=1)))
                if not np.any(dom):keep.append(i)
        pp=[pairs1[i] for i in keep]
        rows=set(v[:nd] for v in pure)
        for r,s in pp:
            if not any(r):rows.add(s);continue
            if not any(s):rows.add(r);continue
            for j in range(1,20):
                rows.add(tuple(F(20,j)*a+F(20,20-j)*b for a,b in zip(r,s)))
        rows=sorted(rows)
        A=np.array(rows,float)
        for name,cost in [("normalized",[F(1)]*nd),("regular physical",rel[:nd])]:
            lp=linprog(np.array(cost,float),A_ub=-A,b_ub=-np.ones(len(rows)),bounds=(0,None),method="highs")
            assert lp.success
            Q=10**10
            yy=[(i,max(0,floor(-v*Q))) for i,v in enumerate(lp.ineqlin.marginals) if v<0]
            use=[sum(y*rows[i][j] for i,y in yy) for j in range(nd)]
            lb=F(sum(y for i,y in yy))/max([F(Q)]+[v/c for v,c in zip(use,cost)])
            print(nd,"arbitrary Borel axes",name,"exact lower",lb,
                  "LP",round(lp.fun,9),"rows",len(rows),"dual support",len(yy),flush=True)
            if name=="normalized" and lb>F(1,2):break

study([(0,0,0),(12,0,0),(0,12,0),(1,3,10),(1,3,-2)],"Radon 12,1,3,2")
study([(0,0,0),(9,0,0),(0,9,0),(1,1,8),(1,1,-1)],"Radon 9,1,1,1")
study([(0,16,0),(0,0,16),(1,-1,1),(16,0,0),(-1,1,-1)],"symmetric split")
```
