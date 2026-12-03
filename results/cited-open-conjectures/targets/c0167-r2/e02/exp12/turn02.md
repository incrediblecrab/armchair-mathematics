```python
from math import isqrt
from functools import lru_cache

# Let G0 denote the graph before subdivision and e=ab-m the number of
# remaining direct cross edges. On the original-vertex zero-sum hyperplane,
# A0+I is bounded above by sqrt(k*k-e): the bipartite complement has a
# k-by-k cross block with k*k-e ones. Also ||ZZ^T|| <= tr(ZZ^T)=2m.
# Thus R > k-e/(2k)+2m/(R-1) suffices for strict nonviolation.
# This bound is independent of which m edges were subdivided.
B = 1 << 80

@lru_cache(None)
def wt(n):
    l = isqrt(B*B//n)
    return l, l + (l*l*n != B*B)

def lower(k,a,b):
    d,h,j = k-1,k-1+b,k-1+a
    terms = [(a*b,h*j)]
    for v,z in ((a,h),(b,j)):
        u = k-v
        terms += [(v*(v-1)//2,z*z),(u*(u-1)//2,d*d),(u*v,z*d)]
    R0 = sum(n*wt(t)[0] for n,t in terms)
    gain = wt(2*h)[0] + wt(2*j)[0] - wt(h*j)[1]
    return R0,gain

miss = []
aggregate = {}
pairtotal = 0
for k in range(2,36):
    allm = individual = residual = 0
    for a in range(1,k+1):
        for b in range(a,k+1):
            pairtotal += 1
            r,g = lower(k,a,b)
            # If these two comparisons hold, every m>=1 passes at once.
            # The second uses R0+gain-1 as a lower bound for every threshold.
            t = r+g-B
            if (2*k*(r-k*B)+a*b*B >= 0 and t > 0 and
                t*(2*k*g-B) > 4*k*B*B):
                allm += 1
                continue
            for m in range(1,a*b+1):
                R = r+m*g
                t = R-B
                excess = 2*k*(R-k*B)+(a*b-m)*B
                if t>0 and t*excess > 4*k*m*B*B:
                    individual += 1
                else:
                    residual += 1
                    miss.append((k,a,b,m))
    aggregate[k] = (allm,individual,residual)
print("number of (k,a,b) triples:",pairtotal)
print("k: (cuts certified for all m at once, additional m certified, residual m)")
print(aggregate)
print("k with residuals:", sorted({v[0] for v in miss}))
print("first residuals:",miss[:18])

# Exact constants to extend the certificate to every k>=36:
# k-R0 <= ab/(8k)*[(k/(k-1))^3+1] < ab/(2k), so T >= k/2-1 >= 4k/9.
# gain >= 1/sqrt(k)-1/k >= 5/k, hence gain-1/(2k) >= 2/T.
assert 36**3 + 35**3 < 4*35**3 and 36*(9-8) >= 18
print("large-k endpoint checks passed")
```
