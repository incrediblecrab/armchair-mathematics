```python
from fractions import Fraction as F
from math import isqrt
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# In the repeated-bit cube write B for the first chain and its complement.
# Partition the other k vertices by their number of POTENTIAL B neighbors:
# P has 0 or 1, Q has 2. For D>=4, a vertex of Q completes the square
# on a unique length-two arc of the isometric B-cycle. Thus a B vertex
# has at most two Q neighbors. Orient retained edges by increasing weight.
S = 10**9
def cost(a,b):
    if a == b:
        return 0
    a,b = sorted((a,b))
    h = isqrt(S*S//a)+1-isqrt(S*S//b)
    return (h*h+S-1)//S

def solve(t):
    K = 2*(t-2)
    rows, rhs, rr, cc, vv, costs = {}, [], [], [], [], []
    def row(key, r):
        rows[key] = len(rows)
        rhs.append(F(r))
    def col(data, c=0):
        j = len(costs)
        costs.append(c)
        for key,v in data.items():
            if v and key in rows:
                rr.append(rows[key]); cc.append(j); vv.append(v)

    # At each degree/type, match stubs going to B or outside, separately
    # for incoming and outgoing edges. Type 0=B, 1=P, 2=Q.
    for z in range(3):
        for a in range(1,t+1):
            for out in (0,1):
                for outside in (0,1):
                    if (z,a,outside) != (0,2,0):
                        row(('stub',z,a,out,outside),0)
    row('k',1)
    ne = len(rows)
    for r in ('root','top','Qbothlower','Qbothupper'):
        row(r,F(1,K))
    row('Pbelow',0); row('Pabove',0)
    for a in range(1,t+1):
        row(('Qcap',a),0)

    for z in range(3):
        for a in range(1,t+1):
            for role in (('ordinary','root','top') if z==0 else ('ordinary',)):
                for p in range(3):          # retained lower B neighbors
                    for q in range(3-p):   # retained upper B neighbors
                        h = a-p-q
                        if h<0 or (z==1 and p+q>1):
                            continue
                        if z==0:
                            if role=='ordinary' and max(p,q)>1: continue
                            if role=='root' and p: continue
                            if role=='top' and q: continue
                            if (role,a,p,q)==('ordinary',2,1,1): continue
                        # The number of lower outside neighbors varies on
                        # an integer interval; endpoints suffice in an LP.
                        lo = int(p==0 and role!='root')
                        hi = h
                        if role=='root': hi=0
                        if role=='top': lo=max(lo,h)
                        if lo>hi: continue
                        for s in {lo,hi}:
                            v = Counter()
                            for out,side,num in ((0,0,p),(1,0,q),(0,1,s),(1,1,h-s)):
                                v['stub',z,a,out,side] -= num
                            v['k'] = int(z!=0)
                            if role!='ordinary': v[role] = 1
                            if z==0:
                                v['Qcap',a] = -min(2,h)
                            if z==1:
                                # Complementation pairs a private potential
                                # lower B neighbor with an upper one.
                                v['Pbelow'] = 2*int(p!=0)-1
                                v['Pabove'] = 2*int(q!=0)-1
                            if z==2:
                                # Only the square across the bottom (top)
                                # can have two lower (upper) B neighbors.
                                v['Qbothlower'] = int(p==2)
                                v['Qbothupper'] = int(q==2)
                            col(v)
    types = [(z,a) for z in range(3) for a in range(1,t+1)]
    for z,a in types:
        for w,b in types:
            if (z,a,w,b)==(0,2,0,2): continue
            e = Counter()
            e['stub',z,a,1,int(w!=0)] += 1
            e['stub',w,b,0,int(z!=0)] += 1
            if (z,w)==(0,2): e['Qcap',a] += 1
            if (w,z)==(0,2): e['Qcap',b] += 1
            col(e,cost(a,b))
    A = coo_matrix((np.array(vv,dtype=np.int64),(rr,cc)),
                   shape=(len(rows),len(costs))).tocsr()
    c = np.array(costs,dtype=np.int64)
    rhsf = np.array(rhs,dtype=float)
    res = linprog(-c/S,A_ub=A[ne:],b_ub=rhsf[ne:],A_eq=A[:ne],
                  b_eq=rhsf[:ne],bounds=(0,None),method='highs')
    assert res.success,res.message
    dual = [round(-v*S) for v in res.eqlin.marginals]
    dual += [max(0,round(-v*S)) for v in res.ineqlin.marginals]
    debts = np.maximum(0,c-A.T@np.array(dual,dtype=np.int64))
    # Missing B-cycle edges <= k+1: except for one missing edge into
    # the top, each needs a distinct retained lower-outside parent edge,
    # and antipodality bounds potential edges of that orientation by k.
    # Thus at most 2(k+1)+2k B vertices miss a cycle edge or touch O.
    # Include the two exceptional B vertices, even when both edges remain.
    M = t*(5+F(4,K))
    return (sum(v*r for v,r in zip(dual,rhs))+M*int(debts.sum()))/S

print("max degree, certified upper bound for (n-2R)/k, strictly below 1",flush=True)
for t in (8,16,24,25,32,40,48,64,80):
    ub = solve(t)
    print(t,ub,ub<1,flush=True)
```
