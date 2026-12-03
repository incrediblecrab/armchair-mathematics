```python
from math import comb
from fractions import Fraction as F
from itertools import combinations
from functools import reduce
from operator import mul

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def K(n,k,j):
    return sum((-1)**i*C(k,i)*C(n-k,j-i) for i in range(k+1))

# Parseval + granularity: 64*I <= 256-sum_{k<4}(4-k)*|8*c_k|.
# Thus the two canonical rows need only be tested at m=21 and m=21,
# respectively (the second one has no feasible profile there).
# Try compressing the first row's bivariate test into just one cubic:
# B_j = sum_{positive x in layer j} (m * |x intersect A| - r*j),
# A the sensitive coordinates at the all-plus endpoint.
# On a Walsh monomial S of degree k>0, the weighted layer generating
# function equals -2*t*(sum_{i in S} w_i)*(1-t)^(k-1)*(1+t)^(m-k-1),
# w_i=m*1_A(i)-r. Hence B_j / C(m-2,j-1) is cubic in j.
def test(m,r,d):
    h=[]
    for j in range(m+1):
        p=4*C(m,j)+sum(d[k]*K(m,k,j) for k in range(1,5))
        assert p%8==0
        h.append(p//8)
    if any(v<0 or v>C(m,j) for j,v in enumerate(h)):
        print(m,d,'invalid layer counts')
        return
    bounds={}
    for j in range(1,m):
        groups=[(m*a-r*j,C(r,a)*C(m-r,j-a)) for a in range(r+1)]
        def extreme(seq):
            rem=h[j]
            z=0
            for w,size in seq:
                t=min(size,rem)
                z+=t*w
                rem-=t
            assert rem==0
            return F(z,C(m-2,j-1))
        bounds[j]=(extreme(groups),extreme(reversed(groups)))
    # Q(1) is known, since exactly the r sensitive neighbors are positive.
    # Q(m-1) depends only on the overlap with the s opposite-sensitive bits.
    s=(8 if r==7 else 8)
    for overlap in [None]+list(range(r+1)):
        bb=bounds.copy()
        if overlap is not None:
            # Positive vertices at this layer omit one insensitive bit;
            # weight of a vertex omitting i is -w_i.
            w=m*overlap-r*s
            bb[m-1]=(F(w),F(w))
        best=None
        for js in combinations(range(2,m),4):
            w=[reduce(mul,(F(1-k,j-k) for k in js if k!=j),F(1)) for j in js]
            val=sum(t*bb[j][int(t>0)] for t,j in zip(w,js))
            if best is None or val<best[0]:
                best=(val,js,w,[bb[j][int(t>0)] for t,j in zip(w,js)])
        print(m,overlap,'required',r*(m-r),'upper',best[0],
              'excluded' if best[0]<r*(m-r) else 'inconclusive',best[1:])
        if overlap is None and best[0]<r*(m-r):
            break

test(21,8,(0,10,0,-14,0))
for m in (21,20,19,18):
    test(m,7,(0,9,-1,-13,1))
```
