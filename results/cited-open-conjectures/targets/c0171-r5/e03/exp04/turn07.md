```python
from math import isqrt
from fractions import Fraction as Q
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

# Strengthen the induced-path screen with a necessary condition on the
# incidences themselves. For any set A of outsiders, let Y=N(A)\A.
# Assign each y in Y to one adjacent center in A, making disjoint stars.
# Joining two components loses at most two leaves; extending the resulting
# tree to span loses none. Thus h >= |Y|-2|A| (also valid for empty A).
#
# Take A to be a random subset of outsiders of degree >=j, independently
# with probability 1/q. If s of a vertex's k relevant neighbors qualify,
# 1-(1-1/q)^s >= s*g(k), g(k)=(1-(1-1/q)^k)/k, by concavity.
# This gives an additive incidence score of total <=h for each (j,q).
# No sampling is used: the expectations are bounded by integer arithmetic.

S = 10**6
policies = [(j,q) for j in (1,3,5,8,12,16,24,32,48,64) for q in (1,2,4)]
labels = ["outsider","nonpath edge","leaf","endpoint"] + policies

@lru_cache(None)
def w(d,e):
    return (S*(d+e)-isqrt(4*S*S*d*e)+d*e-1)//(d*e)

@lru_cache(maxsize=2)
def system(D):
    x,y = np.mgrid[1:D+1,1:D+1]
    masks = (x>=y,y>=3,y>=2)
    d = np.r_[tuple(x[m] for m in masks)+(np.array([1]),)]
    e = np.r_[tuple(y[m] for m in masks)+(np.array([1]),)]
    kind = np.repeat(np.arange(4),[m.sum() for m in masks]+[1])
    oo,internal,end,leaf = [kind==i for i in range(4)]
    k = np.maximum(1,e-np.where(internal,2,1))
    W = np.array([[w(max(a,1),max(b,1)) for b in range(D+1)]
                  for a in range(D+1)],dtype=np.int64)
    rhs = W[d,e]+np.where(internal,(2*W[e,2]+k-1)//k,
                           np.where(end,(W[e,2]+k-1)//k,0))
    rhs[-1] = W[1,D]
    # The RHS distributes backbone costs to path sites using
    # w(a,b)<=w(a,2)+w(b,2) for a,b>=2. A leaf endpoint gets w(1,D).
    A = np.empty((len(d),len(labels)),dtype=np.int64)
    A[:,0] = np.where(leaf,0,S//d+oo*(S//e))
    A[:,1] = (~leaf)*S
    A[:,2] = S*((d==1).astype(int)+(oo & (e==1)))
    A[:,3] = np.where(leaf,S,np.where(end,S//k,0))
    for col,(j,q) in enumerate(policies,4):
        g = np.array([0]+[S*(q**i-(q-1)**i)//(i*q**i)
                          for i in range(1,D+1)])
        u,v = (d>=j).astype(int),(e>=j).astype(int)
        costd = (2*S+q*d-1)//(q*d)
        coste = (2*S+q*e-1)//(q*e)
        # An outsider neighbor counts only if it is not itself selected.
        both = (u*(g[e]*(q-v)//q-costd)
                +v*(g[d]*(q-u)//q-coste))
        A[:,col] = np.where(oo,both,np.where(leaf,0,u*(g[k]-costd)))
    return A,rhs

bank = []
def certificate(D,h,c,t):
    # All coefficients are nonnegative prices. Checking at h suffices
    # for larger slack when each available budget divided by h decreases.
    obj = np.array([h+1,c+h+1,t,2]+[h]*len(policies),dtype=np.int64)
    for d0,z in bank:
        if D<=d0 and obj@z<=h*S:
            return z
    A,b = system(D)
    cuts = np.unique([0,len(b)-1,int(np.argmax(b))])
    for iteration in range(40):
        sol = linprog(obj,A_ub=-A[cuts]/S,b_ub=-b[cuts]/S,
                      bounds=(0,2),method="highs")
        if not sol.success or sol.fun>h+1e-6:
            return None  # not an exclusion
        z = np.maximum(0,np.rint(sol.x*S).astype(np.int64))
        assert max(z)<=2*S+1
        deficit = b*S-A@z
        fixed = z.copy()
        fixed[3] += (max(0,int(deficit[-1]))+S-1)//S
        unit = S//D
        fixed[0] += (max(0,int(deficit[:-1].max()))+unit-1)//unit
        if obj@fixed<=h*S:
            assert max(fixed)<100*S and np.all(A@fixed>=b*S)
            bank.append((D,fixed))
            return fixed
        take = min(20,len(b))
        more = np.argpartition(deficit,-take)[-take:]
        new = np.union1d(cuts,more[deficit[more]>0])
        if len(new)==len(cuts): return None
        cuts = new
    return None

def global_degree(D):
    # Earlier exact screens cover h<=40. At higher h, t<=h+2
    # and c<=(h+1)(D-1). These budget/h ratios decrease with h.
    h=41
    return certificate(D,h,(h+1)*(D-1),h+2)

low,high = 9,10
while high<=80 and global_degree(high) is not None:
    low,high=high,2*high
if high>80: high=81
while high-low>1:
    mid=(low+high)//2
    if global_degree(mid) is None: high=mid
    else: low=mid
print("whole-degree exclusion through",low,flush=True)
z=global_degree(low)
if z is not None:
    print("h>=41 certificate (prices divided by 10^6):",
          [(lab,int(x)) for lab,x in zip(labels,z) if x],flush=True)

def ceilroot(k):
    z=isqrt(k)
    return z+(z*z!=k)

def rank_upper(c,D,t):
    a=Q(2*S,2*S+ceilroot(2*D*S*S))
    b=Q(2*isqrt(D*S*S)-ceilroot(2*D*S*S),D*S)
    return (1-a-b)*t+(c-1)*(1-2*a)

def rank_test(C):
    # In a smallest counterexample of a fixed positive rank, t<2sqrt(D):
    # removing all leaves loses at most one radius and restores at least
    # t/(2sqrt(D)) in R when they are reattached. Thus t<=isqrt(4D-1).
    # F<t+c for D>=3, and the sharper bound F<t+c-1 gives
    # (sqrt(D)-1)^2<c+2, as in the earlier rank screen.
    Ds=[D for D in range(low+1,(1+ceilroot(C+2))**2+1)
        if rank_upper(C,D,isqrt(4*D-1))>max(41,D-2)]
    def test(group):
        if not group: return None
        D,h=group[-1],max(41,group[0]-2)
        t=isqrt(4*D-1)
        if certificate(D,h,C,t) is not None: return None
        if len(group)==1: return (D,h,t)
        m=len(group)//2
        return test(group[:m]) or test(group[m:])
    for i in range(0,len(Ds),8):
        fail=test(Ds[i:i+8])
        if fail: return fail
    return None

for cap in (54,64,80,100,128,160,200):
    fail=rank_test(cap)
    print("rank cap",cap,"first uncertified (D,minimum h,leaf upper bound):",
          fail,flush=True)
    if fail: break
```
