```python
import math
import time
from fractions import Fraction
from functools import lru_cache
from collections import Counter, defaultdict
import numpy as np
from scipy.optimize import linprog

# Test actual degree caps (d,e) for the odd and even parts of h in
# g(z,x)=z*h(z*x). Vanishing of a level SUM is not treated as vanishing
# of that Fourier level. Every coordinate must admit compatible +/- faces,
# and the incidence vectors of these faces must average to the parent.
@lru_cache(None)
def profiles(m):
    C = np.array([math.comb(m,j) for j in range(m+1)])
    end = [0,1,2,m-2,m-1,m]
    interp = []
    for j in range(m+1):
        a = [Fraction(int(C[j]),int(C[t]))*math.prod(
             Fraction(j-s,t-s) for s in end if s!=t) for t in end]
        q = math.lcm(*(x.denominator for x in a))
        interp.append((np.array([int(x*q) for x in a]),q))
    base = np.array(list((i,j) for i in range(C[2]+1) for j in range(C[2]+1)))
    ends = np.empty((len(base),6),dtype=np.int64)
    ends[:,0] = 0
    ends[:,2:4] = base
    inner = sorted(set(range(m+1))-set(end),key=lambda j:-interp[j][1])
    out = []
    for last in (0,1):
        ends[:,5] = last
        for s in range(m+1):
            ends[:,1] = s
            for t in range(m+1):
                ends[:,4] = t
                v = ends
                for j in inner:
                    a,q = interp[j]
                    b = v@a
                    v = v[(b>=0)&(b<=C[j]*q)&(b%q==0)]
                    if not len(v): break
                if len(v):
                    out.append(np.column_stack([v@a//q for a,q in interp]))
    return np.vstack(out)

def kraw(m):
    return np.array([[sum((-1)**i*math.comb(j,i)*math.comb(m-j,k-i)
               for i in range(max(0,k+j-m),min(k,j)+1)) for k in range(6)]
               for j in range(m+1)])

def wins(a,b,D,d,e):
    if not b: return False
    if e==0:
        # A Boolean h whose even part is constant and whose odd part is
        # nonzero is odd: h(x)+h(-x) must be zero for at least one pair.
        return a==0 and b*b>d*D*D
    if (e*a)**2>=max(0,d-e)*b*b:
        return e*a*a+b*b>e*D*D
    gap = d*D*D-b*b-a*a*(d-e)
    return gap<0 or (2*a*b)**2*(d-e)>gap*gap

def excludes(G):
    # A true table gives nonnegative integer multiplicities summing to m,
    # hence 0 belongs to the convex hull of these centered face vectors.
    if not len(G): return "no face"
    if np.any(np.min(G,axis=0)>0) or np.any(np.max(G,axis=0)<0):
        return "range"
    if np.any(np.all(G==0,axis=1)): return None
    scale = np.maximum(1,np.abs(G).max(axis=0))
    sol = linprog(np.zeros(G.shape[1]),A_ub=G/scale,b_ub=-np.ones(len(G)),
                  bounds=(None,None),method="highs")
    if sol.success:
        z = sol.x/scale
        q = np.rint(z*(10**9/max(abs(z)))).astype(np.int64)
        if max(G@q)<0: return "separating plane"
    return None

def run(m):
    start = time.monotonic()
    P = profiles(m)
    C = np.array([math.comb(m,j) for j in range(m+1)])
    C1 = np.array([math.comb(m-1,j) for j in range(m)])
    K1 = kraw(m-1)
    Q0 = profiles(m-1)
    Q = np.vstack((Q0,C1-Q0))
    # V is the negative face of a coordinate; its top two layers are
    # essentially fixed by N_m and N_{m-1}. Store positive and negative
    # oriented child profiles, because the face orientation isn't normalized.
    buckets = {}
    for last in (0,1):
        for t in range(m):
            V = Q[(Q[:,-1]==last)&(Q[:,-2]==t)]
            buckets[last,t] = V
    W = (C-2*P)@kraw(m)
    D = 1<<m
    counts = Counter()
    survivors = defaultdict(list)
    for d,e in [(5,4),(5,2),(5,0),(3,4),(1,4)]:
        caps = np.array([e,d,e,d,e,d])
        keep = np.all((W==0)|(np.arange(6)<=caps),axis=1)
        for i in np.flatnonzero(keep):
            w = W[i]
            if not wins(abs(int(w[0])),abs(int(w[1])),D,d,e): continue
            n = P[i]
            counts["candidate cap/profile pairs"]+=1
            V = np.vstack([buckets[int(n[-1]),t] for t in
                           (int(n[-2]),int(n[-2])-1) if 0<=t<m])
            high = np.minimum(C1,n[1:])
            low = np.maximum(0,n[1:]-np.r_[C1[1:],0])
            V = V[np.all((V>=low)&(V<=high),axis=1)]
            U = n[:-1]-np.column_stack((np.zeros(len(V),dtype=int),V[:,:-1]))
            # U need not be separately looked up. Its layer average has
            # degree <=5 because the parent and V do, except possibly for
            # an extra degree of interpolation; test the degree-6 moment.
            K6 = np.array([sum((-1)**t*math.comb(j,t)*math.comb(m-1-j,6-t)
                         for t in range(max(0,6+j-(m-1)),min(6,j)+1)) for j in range(m)])
            wu,wv = (C1-2*U)@K1,(C1-2*V)@K1
            ka = np.arange(6)
            kb = ka+1
            good = (((C1-2*U)@K6)==0) & np.all(
                ((wu+wv==0)|(ka<=np.where(ka%2,d,e))) &
                ((wu-wv==0)|(kb<=np.where(kb%2,d,e))),axis=1)
            # Reflection of individual inputs allows every peripheral
            # singleton to have the orientation of its level sum.
            good &= (wu[:,0]-wv[:,0])*w[1]>=0
            V = V[good]
            js = np.array([0,1,2,m-3,m-2,m-1])
            G = m*V[:,js]-(js+1)*n[js+1]
            why = excludes(G)
            if why:
                counts[why]+=1
            else:
                counts["survive"]+=1
                survivors[d,e].append((int(w[0]),int(w[1]),n.tolist(),len(V)))
    print("m",m,"counts",dict(counts),"survivors by actual cap",
          {k:len(v) for k,v in survivors.items()},"seconds",round(time.monotonic()-start,1),
          flush=True)
    for k,v in survivors.items(): print(k,"first:",v[:2],flush=True)

for m in (11,12,13,14):
    run(m)
```
