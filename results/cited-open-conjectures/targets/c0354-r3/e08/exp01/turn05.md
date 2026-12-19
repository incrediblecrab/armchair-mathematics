```python
from math import comb, lcm
from functools import lru_cache
from time import monotonic
import numpy as np

start = monotonic()
def S(d,k):
    return sum(comb(d,r) for r in range(min(d,k)+1))
def H(j):
    return S(25,j//2)+S(25,(j-1)//2)

# Audit the FULL right-size menu, not just cuts on three distinguished bits.
# For an occupied segment self-union <=25 implies y<=2^25. All its sets
# have size <=13, so filling every trace through rank 7 is harmless.
hs = np.array([H(j) for j in range(14,26)],dtype=np.int64)
lo,hi = int(hs[0]),int(hs[-1])
assert lo==S(26,7) and hi==1<<25
delta = np.diff(hs)
D = lcm(*map(int,delta))
assert 64*D < 2**63
slopes = np.array([D//int(v) for v in delta]+[0],dtype=np.int64)
def scaled(y):
    f = np.searchsorted(hs,y,side="right")-1
    assert np.all(f>=0) and np.all(y<=hi)
    return (14+f)*D+(y-hs[f])*slopes[f]
assert np.all(scaled(hs)==D*np.arange(14,26))

# For t=d-b-1 the exact greatest compatible partner size of J_y is
# 2^d-|N_t(J_y)|: J_y is a downset, its neighborhood is initial, and
# the complemented partner is terminal. Within rank k, introducing A
# adds C(d-max(A),t) new (k+t)-sets, those whose first k elements are A.
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
for d in range(2,8):
    order = sorted(range(1<<d),key=lambda a:(a.bit_count(),-a))
    direct = np.full((1+(1<<d),1+(1<<d)),-1,dtype=np.int16)
    direct[1:,1:] = [[(a|c).bit_count() for c in order] for a in order]
    direct = np.maximum.accumulate(np.maximum.accumulate(direct,0),1)
    for b in range(d):
        t = d-b-1
        exact = (direct<=b).sum(1)-1
        assert exact[0]==1<<d and exact[1]==(1<<d)-S(d,t)
        for i,A in enumerate(order[1:],2):
            slack = (A&-A).bit_length()-1
            assert exact[i-1]-exact[i]==C(slack,t)

@lru_cache(None)
def slacks(d,k):
    if k==0:
        return np.array([d],dtype=np.uint8)
    if k==d:
        return np.array([0],dtype=np.uint8)
    return np.concatenate((slacks(d-1,k-1),slacks(d-1,k)))

bs = range(20,26)
steps = np.array([[C(s,25-b) for s in range(27)] for b in bs],dtype=np.int64)
tight, feasible, maxslack = [0]*6,[0]*6,[0]*6
def audit(i,sy,mate):
    partner = np.minimum(hi,mate)
    # Checking only the greatest partner proves the inequality for every
    # smaller one; the effective half-rank index is strictly increasing.
    slack = 2*(20+i)*D-sy-scaled(partner)
    assert np.all(slack>=0)
    tight[i] += int(np.count_nonzero(slack==0))
    feasible[i] += int(np.sum(partner-lo+1))
    maxslack[i] = max(maxslack[i],int(np.max(slack)))

for i,b in enumerate(bs):
    audit(i,14*D,np.array([(1<<26)-S(26,7+25-b)],dtype=np.int64))
checked = 1
for k in range(8,14):
    y = S(26,k-1)
    cap = np.array([(1<<26)-S(26,k-1+25-b) for b in bs],dtype=np.int64)
    for prefix in reversed(range(256)):
        if y>=hi:
            break
        r = k-prefix.bit_count()
        if not 0<=r<=18:
            continue
        if r==0:
            s = np.array([18+(prefix&-prefix).bit_length()-1],dtype=np.uint8)
        else:
            s = slacks(18,r)
        n = len(s)
        assert y+n<=hi
        f = 2*k-2+int(prefix<128)
        sy = f*D+(np.arange(y+1,y+n+1,dtype=np.int64)-H(f))*slopes[f-14]
        inc = np.cumsum(steps[:,s],axis=1)
        for i in range(6):
            audit(i,sy,cap[i]-inc[i])
        cap -= inc[:,-1]
        y += n
        checked += n
    assert y==min(hi,S(26,k))
assert checked==hi-lo+1
print("full right menu:",(1<<26)+1,
      "central interval:",(lo,hi),"every central size checked:",checked)
print("exact maximal-partner checks:",6*checked,"common interpolation denominator:",D)
for i,b in enumerate(bs):
    print("b",b,"ordered feasible central pairs",feasible[i],
          "tight effective-index tests",tight[i],"maximum scaled slack",maxslack[i])

# Why the audit is a lossless reduction: write g(y)=scaled(y)/D.
# All original feasible pairs satisfy g(y)+g(y')<=2b by the audit.
# Round each g=j+p to j+1 with common t in [0,1): t<p for even j,
# t>=1-p for odd j, otherwise to j. If two floor indices sum to
# 2b-1, they have opposite parity and p+p'<=1, so at most one rises.
# If floors sum to 2b both fractions vanish. This includes self-tests.
# E[H(rounded index)] is exactly y, hence some feasible common rounding
# preserves or increases the total for ANY nonnegative left weights.
# Verify the integer feasibility criterion directly from the two
# distinguished-bit sections for all rounded index pairs.
def half_union(j,k):
    return max((u|v)+min(25,(j-u)//2+(k-v)//2) for u in (0,1) for v in (0,1))
assert all((half_union(j,k)<=b)==(j+k<=2*b)
           for j in range(14,26) for k in range(14,26) for b in bs)
print("rounded half-rank grid exactly matches the grid already optimized; seconds:",
      round(monotonic()-start,2))
```
