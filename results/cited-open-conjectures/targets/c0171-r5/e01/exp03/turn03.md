```python
from fractions import Fraction as F
from math import isqrt, ceil
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

# Cover many cores at once. In the repeated-bit cube let B be the 2D
# vertices of the first chain and its complement, O the k remaining
# vertices. The ambient cycle on B is isometric even if edges were removed.
# For D>=4 an outside vertex has at most two neighbors on B: they must
# be pairwise at cycle distance 2, and no three such vertices exist.
# k is even. A vertex cannot neighbor both members of an antipodal pair.
# Thus maximum degree t implies k >= 2(t-2).
S = 10**10
def energy_upper(a,b):
    # Upper bound, in units of 1/S, for (1/sqrt(a)-1/sqrt(b))^2.
    if a == b:
        return 0
    a,b = sorted((a,b))
    h = isqrt(S*S//a) + 1 - isqrt(S*S//b)
    return (h*h+S-1)//S

def bound(t, K):
    # Normalize vertex and edge counts by k, assuming k>=K.
    # Variables are nonnegative counts, relaxed to reals.
    vs = [('v',z,a,x) for z in range(2) for a in range(1,t+1)
          for x in range(min(2,a)+1) if (z,a,x)!=(0,2,2)]
    types = [(z,a) for z in range(2) for a in range(1,t+1)]
    es = [('e',z,a,w,b) for i,(z,a) in enumerate(types) for w,b in types[i:]
          if (z,a,w,b)!=(0,2,0,2)]
    cols = vs+es
    rows = [('i',z,a,w) for z,a in types for w in range(2)
            if (z,a,w)!=(0,2,0)] + ['outside']
    ne = len(rows)
    rows += ['cuts','missing-out','parents']
    rid = {key:i for i,key in enumerate(rows)}
    A = lil_matrix((len(rows),len(cols)),dtype=np.int32)
    ci = []
    for j,col in enumerate(cols):
        e = defaultdict(int)
        if col[0]=='v':
            _,z,a,x = col
            # x is the number of incident retained edges going to B.
            e['i',z,a,0] -= x
            e['i',z,a,1] -= a-x
            e['outside'] = z
            # If r cycle edges are absent, sum_B (2-x) = 2r.
            # Each missing incoming cycle edge needs an outside parent,
            # except for one free missing edge at the top. Antipodality
            # interchanges potential B->O and O->B edges, so at most k
            # potential edges go from a lower outside vertex to B.
            if z==0:
                e['cuts'] = 2-x
                e['parents'] = 2-x
                # Every B vertex with x=0 or degree 1 lacks an outgoing
                # cycle edge, except possibly the top. Distinct such
                # vertices account for distinct missing edges.
                e['missing-out'] = 2*int(x==0 or a==1) - (2-x)
            else:
                # An outside vertex must spend an incident edge on its
                # own parent, leaving at most min(x,a-1) children on B.
                e['parents'] = -2*min(x,a-1)
            ci.append(0)
        else:
            _,z,a,w,b = col
            e['i',z,a,w] += 1
            e['i',w,b,z] += 1
            ci.append(energy_upper(a,b))
        for key,val in e.items():
            if key in rid:
                A[rid[key],j] = val
    A = A.tocsr()
    rhs = [F(0)]*(ne-1)+[F(1),2+F(2,K),F(2,K),F(2,K)]
    res = linprog(-np.array(ci)/S,A_ub=A[ne:],b_ub=list(map(float,rhs[ne:])),
                  A_eq=A[:ne],b_eq=list(map(float,rhs[:ne])),
                  bounds=(0,None),method='highs')
    assert res.success, res.message
    # The floating LP only proposes dual multipliers. Prove the bound
    # with integer matrix multiplication and exact rational arithmetic.
    y = [round(-v*S) for v in res.eqlin.marginals]
    y += [max(0,round(-v*S)) for v in res.ineqlin.marginals]
    debt = np.maximum(0,np.array(ci,dtype=np.int64)-A.T@np.array(y,dtype=np.int64))
    # Every remaining column count is <= M: at most 2r base vertices
    # miss a cycle edge, at most 2k base vertices touch O, and every
    # counted edge touches one of those vertices or a vertex of O.
    M = t*(5+F(2,K))
    ub = (sum(q*v for q,v in zip(rhs,y)) + M*int(debt.sum()))/S
    return ub

print("t, minimum k, certified upper bound for (n-2R)/k,"
      " exact lower bound for (R-radius)/k when positive",flush=True)
for t in range(3,25):
    K = max(2,2*(t-2))
    ub = bound(t,K)
    print(t,K,ub,(1-ub)/2 if ub < 1 else 'inconclusive',flush=True)
```
