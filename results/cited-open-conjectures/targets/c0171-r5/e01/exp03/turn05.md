```python
from fractions import Fraction as F
from math import isqrt
from collections import Counter
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# First get a short, LP-independent certificate for ALL two-permutation cores.
# Each original chain with its complement is an isometric 2d-cycle; every
# cube vertex has at most two neighbors on it for d>=4. Hence degree <=4
# for two permutations, also after stretching. For d<=3 this degree bound
# is automatic. Work in the expanded cube with D>=4 and k=n-2D>0.
# Write s for the number of exterior leaves. At most k+1 base-cycle edges
# are absent, by the parent condition and antipodal potential incidences.
# Thus there are <=k+2 base leaves (each except the top misses a distinct
# outgoing edge). At most 2k-s cross edges touch the exterior.
# Base vertices of degree >=3 have at most 3(2k-s) stubs in total:
# each has h>=1 exterior neighbors and degree <=2+h<=3h.
# Exterior nonleaves have <=4(k-s) stubs. A nonzero non-leaf edge energy
# touches a vertex of degree >=3. Its energy is <=(1/sqrt(2)-1/2)^2<1/22.
assert F(3,4) - F(1,22) > 0 and (F(3,4) - F(1,22))**2 < F(1,2)
# Therefore E=n-2R <= (k+2+s)/4 + (10k-7s)/22 <= (21/22)k, since k>=2.
print("Two-permutation certificate: E/k <=",
      F(1,4)+F(10,22)+F(1,4), "; coefficient of s =", F(1,4)-F(7,22),
      "; (R-D)/k >=", (1-(F(1,4)+F(10,22)+F(1,4)))/2, flush=True)

# Now cover arbitrarily many chains by degree bands. Correct the unbounded
# relaxation: eliminating ordinary B-degree-2 vertices and B2->B2 edges
# must PRESERVE the difference of the incoming and outgoing B2 stub rows.
# Refine the exterior by its number j=0,1,2 of potential base neighbors.
# For exterior u, at most three B vertices are at cube distance 2 from u
# when D>=7. Indeed their indices in one parity subcycle C_D have pairwise
# cyclic distance <=2; a clique of C_D^2 has size <=3. Each gives at most
# two length-two walks. Thus sum over neighbors v of u of the number of
# potential B-neighbors of v is <=6, including a cost of 2 for each of the
# j potential base neighbors of u itself.
S = 10**12
def energy(a,b):
    if a == b:
        return 0
    a,b = sorted((a,b))
    h = isqrt(S*S//a)+1-isqrt(S*S//b)
    return (h*h+S-1)//S

def solve(tmin,t,limit):
    K = 2*(tmin-2)
    bins = []
    a = 1
    while a <= t:
        b = a if a<=24 else min(t,a+max(1,a//12))
        bins.append((a,b))
        a = b+1
    rows,rhs,rr,cc,vv,costs = {},[],[],[],[],[]
    def row(key,r):
        rows[key] = len(rows)
        rhs.append(F(r))
    def col(data,c=0):
        j = len(costs)
        costs.append(c)
        data['balance'] += data.get(('s',0,2,1,0),0)-data.get(('s',0,2,0,0),0)
        for key,v in data.items():
            if v and key in rows:
                rr.append(rows[key]); cc.append(j); vv.append(v)

    # z=0 is B; z=1,2,3 have respectively 0,1,2 potential B neighbors.
    types = [(z,a,b) for z in range(4) for a,b in bins]
    for z,a,b in types:
        for out in (0,1):
            for side in (0,1):
                if (z,a,side)!=(0,2,0):
                    row(('s',z,a,out,side),0)
    row('balance',0); row('k',1)
    ne = len(rows)
    for r in ('root','top','two_lower','two_upper'):
        row(r,F(1,K))
    row('cuts',2+F(2,K)); row('parents',F(2,K))
    row('private_lower',0); row('private_upper',0)
    for z,a,b in types:
        row(('cap',z,a),0)

    for z,a,b in types:
        for deg in {a,b}:  # all vertex columns are affine within nonsingleton bins
            for role in (('ord','root','top') if z==0 else ('ord',)):
                for p in range(3):          # retained lower B neighbors
                    for q in range(3-p):   # retained upper B neighbors
                        x = p+q
                        h = deg-x
                        if h<0 or (z and x>z-1): continue
                        if z==0:
                            if role=='ord' and max(p,q)>1: continue
                            if role=='root' and p: continue
                            if role=='top' and q: continue
                            if (role,deg,p,q)==('ord',2,1,1): continue
                        lo = int(not p and role!='root')
                        hi = h
                        if role=='root': hi=0
                        if role=='top': lo=max(lo,h)
                        if lo>hi: continue
                        for l in {lo,hi}:
                            v = Counter()
                            for out,side,num in ((0,0,p),(1,0,q),(0,1,l),(1,1,h-l)):
                                v['s',z,a,out,side] -= num
                            v['k'] = int(z!=0)
                            if role!='ord': v[role] = 1
                            if z==0:
                                v['cuts'] = v['parents'] = 2-x
                                v['cap',z,a] = -min(2,h)
                            else:
                                v['parents'] = -2*q
                                v['cap',z,a] = -min(2*h,6-2*(z-1))
                            if z==2:
                                v['private_lower'] = 2*int(p!=0)-1
                                v['private_upper'] = 2*int(q!=0)-1
                            if z==3:
                                v['two_lower'] = int(p==2)
                                v['two_upper'] = int(q==2)
                            col(v)
    for z,a,b in types:
        for w,c,d in types:
            if (z,a,w,c)==(0,2,0,2) or (z,w) in ((0,1),(1,0)): continue
            e = Counter()
            e['s',z,a,1,int(w!=0)] += 1
            e['s',w,c,0,int(z!=0)] += 1
            if z and w:
                e['cap',z,a] += w-1
                e['cap',w,c] += z-1
            if (z,w)==(0,3): e['cap',z,a] += 1
            if (w,z)==(0,3): e['cap',w,c] += 1
            col(e,max(energy(a,d),energy(b,c)))

    A = coo_matrix((np.array(vv,dtype=np.int64),(rr,cc)),
                   shape=(len(rows),len(costs))).tocsr()
    c = np.array(costs,dtype=np.int64)
    rf = np.array(rhs,dtype=float)
    res = linprog(-c/S,A_ub=A[ne:],b_ub=rf[ne:],A_eq=A[:ne],b_eq=rf[:ne],
                  bounds=(0,None),method='highs',options={'time_limit':limit})
    if not res.success: return res.message
    dual = [round(-v*S) for v in res.eqlin.marginals]
    dual += [max(0,round(-v*S)) for v in res.ineqlin.marginals]
    assert max(map(abs,dual))*int(np.asarray(abs(A).sum(axis=0)).max())+S < 2**63
    debt = np.maximum(0,c-A.T@np.array(dual,dtype=np.int64))
    # Every counted edge touches an exterior vertex or an exceptional B
    # vertex. Exceptional B vertices miss a cycle edge, touch the exterior,
    # or are the root/top: at most 2(k+1)+2k+2. The same count bounds
    # vertex columns. Binning splits, never increases, any column count
    # beyond the total. The omitted unbounded columns have zero cost.
    M = t*(5+F(4,K))
    return (sum(v*r for v,r in zip(dual,rhs))+M*sum(map(int,debt)))/S

start = monotonic()
for lo,hi in ((7,12),(13,24),(25,32),(33,48),(49,64),(65,96),(97,160),(161,256)):
    remaining = 255-(monotonic()-start)
    if remaining<8: break
    ub = solve(lo,hi,min(46.,remaining))
    print("degree band", (lo,hi), "certified E/k bound:",ub,
          "gap/k lower bound:",(1-ub)/2 if isinstance(ub,F) and ub<1 else "inconclusive",
          flush=True)
    if isinstance(ub,str): break
```
