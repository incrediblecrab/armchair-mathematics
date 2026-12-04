```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

from fractions import Fraction as F
from itertools import permutations, product
from time import monotonic
import numpy as np

# Only these twelve vertex orbits remain after the exact CHSH decompositions.
specs = {
    15:(6,{5:1,9:1,10:1,11:1,17:1}),
    16:(8,{9:1,10:1,11:2,18:1,19:1}),
    17:(8,{9:1,10:1,11:1,13:1,17:1,18:1}),
    18:(10,{9:1,10:1,15:1,16:1,18:1,19:1}),
    19:(12,{9:1,10:1,13:2,15:1,16:1,18:2}),
    20:(14,{9:1,10:2,11:2,12:2,16:1,19:2}),
    21:(8,{1:1,3:1,5:1,9:1,11:1,13:1,17:1}),
    22:(10,{5:1,7:1,10:1,11:1,15:1,17:1,19:1}),
    23:(12,{5:1,9:1,10:2,11:2,12:1,16:1,19:1}),
    24:(16,{7:1,9:1,10:2,15:1,16:2,18:2,19:1}),
    25:(10,{4:1,5:1,9:1,10:1,11:1,13:1,15:1,18:1}),
    26:(12,{6:1,7:1,9:1,10:1,15:1,16:1,18:1,19:1})
}
R = np.array(sorted(v for v in product((-1,0,1),repeat=4)
                    if sum(x!=0 for x in v) in (2,4)
                    and next(x for x in v if x)==1),dtype=np.int64)
S = np.array([(1,)+v for v in product((-1,1),repeat=3)],dtype=np.int64)
D = 1 << 22

def key(v):
    return tuple(map(int,v if next(x for x in v if x)>0 else -v))

def group_x(H,w):
    original = sorted((key(v),a) for v,a in zip(H.T,w))
    group = []
    for p in permutations(range(4)):
        for s in S:
            if sorted((key(v[list(p)]*s),a) for v,a in zip(H.T,w))==original:
                group.append((list(p),s))
    seen,out = set(),[]
    for s in S:
        if tuple(s) not in seen:
            out.append(s)
            seen.update(key(s[p]*d) for p,d in group)
    assert len(seen)==8
    return out

cases = {}
for i,(den,spec) in specs.items():
    H = R[list(spec)].T.copy()
    w = np.array(list(spec.values()),dtype=np.int64)
    assert max(abs(S@H)@w)==den
    cases[i] = den,H,w,group_x(H,w)

def ceilfrac(x):
    return -(-x.numerator//x.denominator)

def polygon(q):
    # Consecutive exact tangents touch the circle at stereo parameters a,b.
    # Their intersection is ((1-ab)/(1+ab),(a+b)/(1+ab)).
    # Reflecting a coordinatewise outward rounding into all four quadrants
    # encloses the exact tangent polygon, hence encloses the unit disk.
    z = [F(0),F(1,128*q)]
    while z[-1] < 1:
        z.append(min(F(1),3*z[-1]/2))
    P = []
    for a,b in zip(z,z[1:]):
        x,y = (1-a*b)/(1+a*b),(a+b)/(1+a*b)
        assert all((1-v*v)*x+2*v*y==1+v*v for v in (a,b))
        P.append((ceilfrac(D*x),ceilfrac(D*y)))
    assert all(0<=x<=D and 0<=y<=D for x,y in P)
    return np.array(P,dtype=np.int64)

def upper(qX,Y,w):
    # q<=128, |X|,|Y|<=4D, so squares and the ceiling check fit int64.
    n = qX*qX+Y*Y
    k = np.sqrt(n).astype(np.int64)
    k += k*k<n
    assert (k*k>=n).all()
    return k@w

def check(q,P,rid,deadline):
    den,H,w,XS = cases[rid]
    n = len(P)
    lim = den*D*(40*q*q+19)//(40*q)
    absH = abs(H)
    rowmass = absH@w
    exact_y_cases = 0
    for start in range(0,n**4,24000):
        if monotonic()>deadline:
            return "time",exact_y_cases
        idx = np.unravel_index(np.arange(start,min(start+24000,n**4)),(n,)*4)
        ids = np.stack(idx,axis=1)
        x,y = P[:,0][ids],P[:,1][ids]
        totalY = y@rowmass
        for sign in XS:
            qX = q*((x*sign)@H)
            need = abs(qX)@w+totalY>lim
            if not need.any():
                continue
            qX,ym = qX[need],y[need]
            rem = upper(qX,ym@absH,w)>lim
            if not rem.any():
                continue
            qX,ym = qX[rem],ym[rem]
            exact_y_cases += len(ym)
            for sy in S:
                bad = upper(qX,(ym*sy)@H,w)>lim
                if bad.any():
                    j = np.flatnonzero(bad)[0]
                    return ("unresolved",ids[need][rem][j].tolist(),
                            sign.tolist(),sy.tolist()),exact_y_cases
    return "pass",exact_y_cases

# Write F(t) for the unnormalized projected optimum with W=diag(1,t).
# Certify F(t) <= 1 + (19/40)t^2 at the endpoints. F is convex in t.
# Adjacent endpoint ratios <=3/2 give chord t^2 inflation <=25/24.
# (19/40)(25/24) < 1/(1+sqrt(1+1/64)), so the chord stays below
# sqrt(1+t^2) on every completed interval.
start = monotonic()
deadline = start+260
done = []
for q in (8,12,16,24,32,48,64,96,128):
    P = polygon(q)
    passed = []
    sharper = 0
    for rid in cases:
        result,num = check(q,P,rid,deadline)
        sharper += num
        if result=="pass":
            passed.append(rid)
        else:
            print("q",q,"id",rid,result,flush=True)
            if result=="time":
                break
    print("q",q,"quadrant vertices",len(P),"certified ids",passed,
          "tuples requiring transverse signs",sharper,
          "seconds",round(monotonic()-start,1),flush=True)
    if len(passed)==len(cases):
        done.append(q)
    if monotonic()>deadline:
        break
print("Endpoints certified for all twelve:",done)
```
