```python
from math import comb
from fractions import Fraction
from functools import cache
import numpy as np

d = 13
layers = [(a,b) for a in range(6) for b in range(6-a)]
H = np.array([8192,3172,1588,598,158,26,3172,968,370,112,22,
              1588,370,98,18,598,112,18,158,22,26], dtype=np.int64)
C = lambda n,k: comb(n,k) if 0 <= k <= n else 0
@cache
def L(n,k):
    return sum(C(n,i) for i in range(k+1))

# Enumerate the graph vertices but not its quadratic-size adjacency matrix.
pr = np.array([[(S & ((1<<j)-1)).bit_count() for j in range(14)]
               for S in range(8192)],dtype=np.int16)
ks = pr[:,-1]
peak = (2*pr-np.arange(14)).max(axis=1)
ss, ids = [], []
for h,(a,b) in enumerate(layers):
    ix = np.flatnonzero(peak >= np.maximum(2*a,2*ks+2*b-13))
    ss.extend(ix)
    ids.extend([h]*len(ix))
ss, ids = np.asarray(ss), np.asarray(ids)
P = pr[ss].T.copy()
K = ks[ss]
A,B = np.asarray(layers,dtype=np.int16)[ids].T
Z = (13-np.arange(14)[:,None]-K[None,:]+P).astype(np.int16)
cell = 14*ids+K
assert len(ids)==28382

def uniform_cap(a,b,k):
    t = max(2*a,2*k-13+2*b)
    if t>k: return 0
    if t<=max(0,2*k-13): return C(13,k)
    return max(sum(C(t+2*i,j)*C(13-t-2*i,k-j)
                   for j in range(t+i,k+1))
               for i in range(min(k-t,(13-t)//2)+1))
rank_caps = np.array([[uniform_cap(a,b,k) for k in range(14)] for a,b in layers])
def profile(mask):
    sizes = np.bincount(cell[mask],minlength=14*len(layers)).reshape(-1,14)
    return np.minimum(H,np.minimum(sizes,rank_caps).sum(axis=1))

# Replay the pointwise leaf inequalities from turn 1.
ab = np.asarray([(p,q) for p in range(2,487) for q in range(p,487)],dtype=np.int64)
ps,qs = ab.T
choose = np.array([[C(n,i) for i in range(7)] for n in range(487)],dtype=np.int64)
ls = np.array([[L(n+2*i,i) for i in range(7)] for n in range(487)],dtype=np.int64)
prod = 2*ls[ps]*ls[qs,::-1]
best = prod.max(axis=1)
w = np.stack([choose[ps,a]*choose[qs,b] for a,b in layers],axis=1)
branches = [(w@H)>best]
for r in range(7):
    for e in range(2):
        j=2*r+e
        cap=profile((P[j]>=A+r)&(Z[j]>=B+6-r))
        top=choose[ps,r]*choose[qs,6-r]
        branches.append((top>0)&(top+w@cap>best))
print("initial branch counts:",[int(x.sum()) for x in branches],flush=True)

# With T(r,0), omissions from a block of u=p+2r are <=r, and
# inclusions in the other block of v=q+2t+1 are <=t+1.
# Everything below the boundary contributes at most L(u,r)L(v,t).
# On boundary level (i,t+1), the left omission sets and right inclusion
# sets cannot be simultaneously disjoint. The Kneser direct-product
# Hoffman bound is max(i/u,(t+1)/v): each normalized Kneser factor
# has spectrum (-1)^j C(m-h-j,h-j)/C(m-h,h), 0<=j<=h,
# and the product spectrum consists of products. For i=0 use [1].
# T(r,1) uses the identical calculation after reverse complementation.
@cache
def boundary_upper(p,q,r):
    u,v,t=p+2*r,q+2*(6-r)+1,6-r
    k=t+1
    bulk=L(u,r)*L(v,t)
    return bulk+sum(C(u,i)*C(v,k)*max(i*v,k*u)//(u*v) for i in range(r+1))
single_left=[]
for t in range(1,15):
    r,e=divmod(t-1,2)
    for idx in np.flatnonzero(branches[t]):
        p,q=map(int,ab[idx])
        upper=boundary_upper(q,p,6-r) if e else boundary_upper(p,q,r)
        if upper>best[idx]:
            single_left.append((t,p,q,upper,int(best[idx])))
print("single-sextic unresolved:",len(single_left),
      "by branch:",[sum(row[0]==t for row in single_left) for t in range(1,15)])
print("first unresolved singles:",single_left[:12],flush=True)

# Zero sextics: classify a nonempty clique by
# U=max a, V=max b, j=min rank at a=U, l=max rank at b=V.
# An anchor of rank j can be replaced by its dominating prefix [j].
# Thus P[j]>=a+U, Z[j]>=b, P[l]>=a and Z[l]>=b+V.
# Every member also has a+U<=rank<=13-b-V by compatibility with
# both extremal anchors. This branch certificate only uses necessary
# conditions; no lack of a witness is inferred from a failed bound.
profiles=[]
for U in range(6):
    for V in range(6):
        base=(A<=U)&(B<=V)&(K>=A+U)&(K<=13-B-V)
        for j0 in np.unique(K[base&(A==U)]):
            j=int(j0)
            m=base&((A<U)|(K>=j))&(P[j]>=A+U)&(Z[j]>=B)
            for l0 in np.unique(K[m&(B==V)]):
                ell=int(l0)
                v=m&((B<V)|(K<=ell))&(P[ell]>=A)&(Z[ell]>=B+V)
                if not (np.any(v&(A==U)&(K==j)) and
                        np.any(v&(B==V)&(K==ell))):
                    continue
                profiles.append(((U,V,j,ell),profile(v)))

idx=np.flatnonzero(branches[0])
p0,q0=ps[idx],qs[idx]
count=np.zeros(len(idx),dtype=np.int32)
upper=np.zeros(len(idx),dtype=np.int64)
live=[]
for key,vec in profiles:
    u=w[idx]@vec
    u=np.where((p0>=key[0])&(q0>=key[1]),u,0)
    np.maximum(upper,u,out=upper)
    passed=u>best[idx]
    count+=passed
    if passed.any():
        live.append((key,int(passed.sum())))
left=idx[count>0]
all_left=set(map(tuple,ab[left].tolist()))|{(p,q) for _,p,q,_,_ in single_left}
print("zero: feasible anchor quadruples",len(profiles),"live",len(live),
      "unresolved pairs",len(left),"unresolved (pair,quadruple) leaves",int(count.sum()))
print("live anchor quadruples by multiplicity:",sorted(live,key=lambda x:-x[1])[:24])
print("unresolved distinct pairs, either branch:",len(all_left))
if all_left:
    order=[]
    for p,q in all_left:
        b=sorted((2*L(p+2*r,r)*L(q+12-2*r,6-r) for r in range(7)),reverse=True)
        order.append((Fraction(b[0]-b[1],b[0]),p,q,b[0],b[1]))
    print("closest residual product splits:",[x[1:] for x in sorted(order)[:16]])
for p,q in [(60,80),(33,44),(3,4),(2,2)]:
    at=np.flatnonzero((p0==p)&(q0==q))
    if len(at):
        h=int(at[0])
        print("zero certificate summary p,q,largest upper,B,live quads:",
              p,q,int(upper[h]),int(best[idx[h]]),int(count[h]))
```

