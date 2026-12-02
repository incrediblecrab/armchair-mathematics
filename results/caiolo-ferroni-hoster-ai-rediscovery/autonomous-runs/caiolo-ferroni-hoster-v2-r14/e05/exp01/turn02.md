```python
from itertools import combinations
from math import comb
from fractions import Fraction as Q
import numpy as np

# Bound the weighted-mean inequality simultaneously for all masks of a
# given size. Start with a formal lattice in which every ambient plane
# and hyperplane is present, but only the actually spanned lines are.
# With n retained points, e empty lines and u singleton lines:
# A=4096(n-85)+64e, W1'=4096n-64u,
# W3'=16(357n-5*5797)+84e, W13'=16*357n-84u.
# Removing singleton planes adds 4 to W1 and W13 per plane. No plane
# is empty; removing a plane with a rank-2 intersection changes none
# of these four entries (there is a maximum below that plane).
# A nonspanned hyperplane has a binary plane F as its retained span.
# Removing it leaves A,W1 unchanged and subtracts a_F,v_F from W3,W13,
# where a_F=|mu(0,F)|, v_F=sum_p |mu(p,F)|.
# Thus, writing D'=W1' W3'-A W13', the actual defect is
# D' + 4*(#singleton planes)*(W3'-A) - sum_missing_H(W1*a_F-A*v_F).
# W3'>=W3>=A by the single-cut flag identity.

lines = sorted(set(tuple(sorted((a,b,a^b))) for a,b in combinations(range(1,32),2)))
def span3(a,b,c):
    return tuple(sorted((a,b,c,a^b,a^c,b^c,a^b^c)))
planes = sorted({span3(a,b,c) for a,b,c in combinations(range(1,32),3) if a^b!=c})
dis = np.array([[set(l).isdisjoint(f) for l in lines] for f in planes],dtype=np.int64)
G = dis.T@dis
I = np.eye(155,dtype=np.int64)
assert (dis.sum(axis=0)==64).all() and (dis.sum(axis=1)==64).all()
assert ((G-16*I)@(G-128*I)==(4096-16)*(4096-128)//155).all()
# Therefore the squared nontrivial singular values are at most 128.
# Each binary F disjoint from NONE of the k selected lines contributes
# exactly two missing conjugate hyperplanes. Expander mixing bounds the
# number of such F by floor(155*(155-k)/(32*k+155-k)).

fano = [set(l) for l in lines if max(l)<8]
local = []
for m in range(128):
    chosen = [fano[i] for i in range(7) if m>>i&1]
    j = len(chosen)
    af = 8+8*j
    vf = af+6+2*sum(any(p not in l for l in chosen) for p in range(1,8))
    local.append((j,af,vf))

# Exactly D'/4^5 = 1428*n + sum_{spanned L} (21*n-425*|L|).
# Partition ambient lines by b=0,1,3 binary points. For b=0,1
# the occupancy is b+j for j selected extra points. We lower-bound
# the sum with quadratic minorants in j, using exact first and
# second factorial moments. All denominators divide 120.
def minorants(b,n):
    J = range(6-b)
    f = [(21*n-425*(b+j)) if b+j>=2 else 0 for j in J]
    out = set()
    for a,c,d in combinations(J,3):
        v2 = 2*(Q(f[d]-f[c],d-c)-Q(f[c]-f[a],c-a))/(d-a)
        v1 = Q(f[c]-f[a],c-a)-Q(a+c-1,2)*v2
        v0 = f[a]-a*v1-comb(a,2)*v2
        if all(v0+v1*j+v2*comb(j,2)<=f[j] for j in J):
            z = tuple(120*t for t in (v0,v1,v2))
            assert all(t.denominator==1 for t in z)
            out.add(tuple(map(int,z)))
    assert out
    return out

def balanced_pairs(total,bins):
    a,b = divmod(total,bins)
    return (bins-b)*comb(a,2)+b*comb(a+1,2)

ans = []
for k in range(156):
    n = 31+2*k
    pairs = comb(k,2)
    # x = number of intersecting pairs among the selected binary lines.
    # Their intersection is unique, so x=sum_p binom(degree(p),2).
    # In the complement degrees are 15-degree(p).
    low = max(balanced_pairs(3*k,31),0,pairs-32*k)
    high = min(pairs,21*k,comb(155-k,2)-31*105+42*k)
    assert low<=high
    x = np.arange(low,high+1,dtype=np.int64)
    def lower(b,count,first,second):
        return np.maximum.reduce([a*count+c*first+d*second for a,c,d in minorants(b,n)])
    # Two different owners supplying extras contribute 4 pairs on
    # b=1 lines if they intersect, and 4 pairs on b=0 lines otherwise.
    lb0 = lower(0,3472,112*k,4*(pairs-x))
    lb1 = lower(1,2170,56*k,4*x)
    fixed = (155-k)*(21*n-425*3)+k*(21*n-425*5)
    lowerD0 = 1024*(Q(int((lb0+lb1).min()),120)+fixed+1428*n)
    # Every empty line is b=0. At most 112k of those have any extras.
    # A and each |mu(p,1)| are monotone under spanning restriction
    # (extend an ordering and retain the old NBC bases).
    amin = max(1024,4096*(n-85)+64*max(0,3472-112*k))
    wmax = 4096*n
    badF = 155*(155-k)//(32*k+155-k)
    penalty = 2*badF*max([0]+[wmax*af-amin*vf for j,af,vf in local if j<=k])
    ans.append((k,lowerD0,lowerD0-penalty,badF,amin))
def runs(ks):
    result = []
    for k in ks:
        if result and result[-1][1]==k-1:
            result[-1] = (result[-1][0],k)
        else:
            result.append((k,k))
    return result
print("unconditionally certified toggle counts:",runs(k for k,_,v,_,_ in ans if v>0))
print("certified if every hyperplane is spanned:",runs(k for k,v,_,_,_ in ans if v>0))
for k in (0,5,10,15,20,25,30,35,40,45,50,60,80,100,155):
    print("k, D' lower, actual D lower, upper #missing conjugate pairs, A lower:",ans[k])
print("exact complete masks covered:",sum(comb(155,k) for k,_,v,_,_ in ans if v>0),"of",2**155)
```
