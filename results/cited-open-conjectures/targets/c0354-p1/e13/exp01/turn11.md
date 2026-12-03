```python
from functools import cache
from itertools import product
from math import comb
import numpy as np

# Find a sparse, replayable obstruction to the original slice LP, starting
# from an actual zero-top product. Then test the suggested change on traces.
@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,k):
    return sum(C(n,h) for h in range(k+1))

@cache
def B(d,p,q):
    if min(p,q)==0:
        n=d+p+q
        t=max(p,q)
        if not t: return 1 << n
        r,e=divmod(n-t,2)
        return (1 << e)*L(t+2*r,r)
    s=d//2
    return 2*max(L(p+2*r,r)*L(q+2*s-2*r,s-r) for r in range(s+1))

d,p,q,r,t=17,4,4,4,4
base=B(d,p,q)
layers=[(a,b) for a,b in product(range(5),repeat=2) if a+b<8]
w=[C(p,a)*C(q,b) for a,b in layers]
x0=[2*L(8,4-a)*L(8,4-b) for a,b in layers]
assert sum(x*y for x,y in zip(w,x0))==base-2

m=np.arange(1<<d,dtype=np.int32)
pre=[np.zeros(len(m),dtype=np.int16)]
peak=pre[0].copy()
for j in range(1,d+1):
    pre.append((pre[-1]+((m>>(j-1))&1)).astype(np.int16))
    np.maximum(peak,2*pre[-1]-j,out=peak)
rank=pre[-1]

rows=[]
for i in range(5):
    for j in range(5):
        if not i+j: continue
        for u,v in product(range(i+1),range(j+1)):
            co=[C(p-i,a-u)*C(q-j,b-v) for a,b in layers]
            rhs=B(d-2*(u+v),p-i+2*u,q-j+2*v)
            used=sum(z*h for z,h in zip(co,x0))
            # Direct count of the restricted product minus its two deleted tops.
            assert used==2*(L(12-i,4-u)*L(12-j,4-v)
                            -C(4-i,4-u)*C(4-j,4-v))
            assert used<=rhs
            rows.append(((i,j,u,v),co,rhs-used))

good={}
pm={}
for h,(a,b) in enumerate(layers):
    good[a,b]=(peak>=2*a)&(peak>=2*rank+2*b-d)
    pm[a,b]=(pre[8]>=4+a)&(rank-pre[9]<=4-b)
    assert np.all(~pm[a,b]|good[a,b]) and pm[a,b].sum()==x0[h]
    cap=min(int(good[a,b].sum()),B(d-2*(a+b),2*a,2*b))
    co=[0]*len(layers)
    co[h]=1
    assert cap>=x0[h]
    rows.append((("box",a,b),co,cap-x0[h]))

def headroom(changes):
    allowance=[]
    for tag,co,slack in rows:
        k=sum(co[layers.index(cell)]*mult for cell,mult in changes.items())
        if k: allowance.append((slack//k,tag,k,slack))
    h=min(x[0] for x in allowance)
    return h,[x[1:] for x in allowance if x[0]==h]

for changes in ({(4,0):1},{(0,4):1},{(4,0):1,(0,4):1}):
    h,tight=headroom(changes)
    gain=sum(C(4,a)*C(4,b)*y for (a,b),y in changes.items())
    print("increments",changes,"maximum common integer increment",h,
          "weight at maximum",base-2+h*gain,"limiting rows",tight)
assert headroom({(4,0):1})[0]>=3
print("Minimal-description false lead: product layer counts minus both tops,"
      " then add 3 to C[4,0]. Exact weight",base+1,
      "proper fixed-pattern rows",sum(isinstance(tag[0],int) for tag,co,h in rows))

# Freeze all actual product traces except the two tops and the whole layer
# (4,0). Determine every candidate in (4,0) compatible with those frozen
# traces. One latest representative for each (left count,free bit,right
# count) suffices: every other realization has at least its prefix counts.
def pass_array(c,R,f,a=4,b=0):
    mx=np.maximum.reduce([pre[j]+(R&((1<<j)-1)).bit_count()-j
                          for j in range(d+1)])
    return (mx>=a+c)&(mx>=rank+R.bit_count()+b+f-d)

free=good[4,0].copy()
tested=0
for c,f in layers:
    if (c,f)==(4,0): continue
    for l,z,h in product(range(4+c,9),range(2),range(5-f)):
        R=(((1<<l)-1)<<(8-l)) | (z<<8) | (((1<<h)-1)<<(17-h))
        assert pm[c,f][R]
        free &= pass_array(c,R,f)
        tested+=1
assert np.all(~pm[4,0]|free)
outs=np.flatnonzero(free&~pm[4,0])
print("Actual trace test: frozen-product representatives",tested,
      "self-passing traces in altered layer",int(good[4,0].sum()),
      "surviving old traces",int(pm[4,0].sum()),
      "surviving outsider traces",len(outs),"first masks",outs[:10].tolist())
if not len(outs):
    print("Exact optimum with all other zero-top product layers frozen:",base-2)

# Resolve the last one-set ambiguity in the SINGLE-top upper bound.
# Equality forces maximum size in every X-omission rank. At rank i=0,
# Y-boundary profiles form an intersecting 5-uniform family on 13 points.
# By EKR's strict-range equality case (13>2*5), it is a full star.
# Every other boundary Y-set must hit every petal of that star.
Y=13
boundary=[v for v in range(1<<Y) if v.bit_count()==5]
for center in range(Y):
    star=[v for v in boundary if v>>center&1]
    assert len(star)==495
    transversal=[v for v in boundary if all(v&g for g in star)]
    assert transversal==star
    if center:
        # A clique reaching the upper bound is closed under left shifts
        # inside Y: adding dominated realizations preserves prefix passage
        # and stays inside the same top's envelope, whose bound is B.
        v=next(g for g in star if not (g&1))
        shifted=(v^(1<<center))|1
        assert shifted not in star
# Thus the center must be the FIRST Y-coordinate. Equality fills the
# radius-4 product, including both tops, impossible in an exactly-one
# branch. Reverse complementation handles the other top.
low=L(12,4)*L(13,4)
caps=[max(C(11,i-1)*C(13,5),C(12,i)*C(12,4)) for i in range(5)]
assert low+sum(caps)==base and sum(C(12,i)*495 for i in range(5))==sum(caps)
print("Exactly-one-top maximum (each orientation):",base-1,
      "attainment: radius-4 product minus the other unit-weight top")
```
