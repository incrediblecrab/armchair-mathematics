```python
import numpy as np
from itertools import product, accumulate
from collections import Counter

# Test a necessary condition on the C5 quotient, without restricting
# the affine coordinate at all. In this experiment c_i(d)=s_i*d mod 5;
# arbitrary digit-independent offsets do not affect balance.
#
# Split 34 ordinary labels into two consecutive gadgets of size 17.
# Each gadget has position blocks (9,4,4). Choose any two of its first
# 11 labels as pins. Each pin occupies a contiguous 4-slot block with
# three of the six largest labels; the other 9 core labels occupy the
# 9-block. On deleting the fillers the two pin positions are arbitrary.
# Filler digits contribute independent factors of mass 4! per block:
# smaller labels outside a filler block to its right have fixed count.
# These factors cannot vanish at a primitive fifth root. Thus a bad
# two-pin histogram in EACH gadget gives a bad global Young histogram.
def parts(n,k):
    if not n:
        yield ()
    for i in range(min(n,k),0,-1):
        for p in parts(n-i,i):
            yield (i,)+p
shape=(9,9,4,4,4,4,2)
def dom(p,q):
    return all(x>=y for x,y in zip(accumulate(p+(0,)*36),accumulate(q+(0,)*36)))
D=[p for p in parts(36,36) if dom(p,shape)]
Z=[p for p in D if sum(x*(x-1)//2-i*x for i,x in enumerate(p))==0]
print("Young shape",shape,"dominating shapes",len(D),"zero content",Z)
assert not Z

# Evaluate zeta_5 -> 3 in F_11. Nonzero is an exact certificate of
# nonuniformity over the integers. Split the core after label 6.
# F[lo,p,a] is the weighted count of low words placing label a at p.
# Propagate deterministic probes on final ordered pairs BACK through
# insertions of labels 7..11. If all two-pin histograms balance then
# F[lo,:,a] annihilates each resulting column at every high label b.
S=np.array(list(product(range(5),repeat=5)),dtype=np.int16)
N=len(S)
roots=np.array([pow(3,k,11) for k in range(5)],dtype=np.int16)
def move(n,m,d):
    ix=np.arange(n)
    t=m-1-d
    ix[t:m-1]+=1
    ix[m-1]=t
    return ix
F=np.broadcast_to(np.eye(6,dtype=np.int16),(N,6,6)).copy()
for m in range(2,7):
    H=np.zeros_like(F)
    for d in range(m):
        ix=np.argsort(move(6,m,d))
        H+=roots[S[:,m-2]*d%5,None,None]*F[:,ix,:]
    F=H%11

R=5
rng=np.random.default_rng(20261204)
probes=rng.integers(0,11,size=(11,11,R),dtype=np.int16)
def back(high):
    X=np.broadcast_to(probes,(len(high),11,11,R)).copy()
    for m in range(11,6,-1):
        Y=np.zeros_like(X)
        for d in range(m):
            ix=move(11,m,d)
            Y+=roots[high[:,m-7]*d%5,None,None,None]*X[:,ix[:,None],ix[None,:],:]
        X=Y%11
    return X[:,:6,6:,:].reshape(len(high),6,5*R)

# Canonical row span lets us combine all 5^10 low/high choices without
# recomputing the same annihilator test.
def basis(cols):
    piv={}
    for v in cols.T:
        a=v.copy()
        for k,r in sorted(piv.items()):
            if a[k]:
                a=(a-a[k]*r)%11
        nz=np.flatnonzero(a)
        if not len(nz):
            continue
        k=int(nz[0])
        a=a*pow(int(a[k]),-1,11)%11
        for j,r in list(piv.items()):
            if r[k]:
                piv[j]=(r-r[k]*a)%11
        piv[k]=a
        if len(piv)==6:
            return tuple(map(tuple,np.eye(6,dtype=np.int16)))
    return tuple(tuple(piv[k]) for k in sorted(piv))

groups=Counter()
representatives={}
for start in range(0,N,125):
    for j,M in enumerate(back(S[start:start+125])):
        B=basis(M)
        groups[B]+=1
        representatives.setdefault(B,start+j)
rankhist=Counter()
survive=0
example=None
for B,count in groups.items():
    rankhist[len(B)]+=count
    rows=np.array(B,dtype=np.int16).reshape(-1,6)
    ok=np.all((rows@F)%11==0,axis=(1,2))
    survive+=int(np.sum(ok))*count
    if np.any(ok) and example is None:
        example=(S[np.flatnonzero(ok)[0]].tolist(),S[representatives[B]].tolist())
print("low tables",N,"zero one-pin matrices",int(np.all(F==0,axis=(1,2)).sum()))
print("high tables by certified column rank",sorted(rankhist.items()))
print("distinct probe spans",len(groups),"linear C5 slope patterns tested",N*N,
      "not rejected",survive,"first unrejected (low,high)",example)

# Direct independent integer check of a concrete obstruction for the
# common unit slope, using occupied positions (sum over only 9! words
# per pin fiber). Exact histogram by inversion count mod 5.
from functools import lru_cache
def hist(pins,slots):
    fixed=dict(zip(slots,pins))
    pinned=set(pins)
    @lru_cache(None)
    def dp(mask):
        j=mask.bit_count()
        if j==11:
            return (1,0,0,0,0)
        out=[0]*5
        choices=(fixed[j],) if j in fixed else (x for x in range(11) if x not in pinned)
        for x in choices:
            if mask>>x&1:
                continue
            d=x-(mask&((1<<x)-1)).bit_count()
            for h,c in enumerate(dp(mask|1<<x)):
                out[(h+d)%5]+=c
        return tuple(out)
    return dp(0)
from itertools import combinations
witness=None
for pins in combinations(range(1,10),2):
    if max(pins[0],pins[1]-pins[0]-1,10-pins[1])>=5:
        continue
    for slots in combinations(range(1,10),2):
        if max(slots[0],slots[1]-slots[0]-1,10-slots[1])>=5:
            continue
        h=hist(pins,slots)
        if len(set(h))>1:
            witness=(tuple(x+1 for x in pins),tuple(x+1 for x in slots),h)
            break
    if witness:
        break
print("common unit slope: first bad 1-based (pin labels, pin positions, exact histogram)",witness)
```
