```python
from math import comb
from functools import cache

# A(t,i) is the cardinality of the one-block Katona extremum on t+2i points.
def katrow(t, I):
    row = [1]
    for i in range(1, I+1):
        row.append(4*row[-1] + (t-1)*comb(t+2*i-2, i-1)//i)
    return row

def V(p,s):
    return sum(comb(p+s,i) for i in range(s+1))

# Test an all-k bridge. Let H be the high-selector count and Z count the
# opposite traces j<=d-a. At each Y-size r<=k, complement just the D-trace
# of size j>=a at the level-counting stage. The ratio of opposite to high
# counts is prod_{u=1}^{2j-d}(m-r-j+u)/(r-j+u) >= (1+q/k)^(s+1).
# The X-fiber at Z has size 1. Thus |F|/A(q,k) <= max(2^s,(V+t)/(1+t))
# with t=(1+q/k)^(s+1). The first term loses strictly to the unshifted
# product for s>=2. We need only dominate the fraction.
#
# For q>=2k put r0=1+q/k>=3 and move 2j Y-coordinates, j=ceil(s/2).
# The cost A(q,k)/A(q,k-j) is <= (4+2q/k)^j <= r0^(2j), by the
# recurrence above and k-j+1 >= k/2. The new X factor is >= 2^(s%2)*V.
# Hence the product ratio is >= 2V/r0^(s+1), greater than (V+t)/(1+t)
# whenever that fraction exceeds 2^s. This leaves 0 <= (q-1)/k <= 2.

def bridge(s,K):
    f,e = divmod(s,2)
    @cache
    def yrow(b):
        return katrow(b+1,K)

    # For k>=K and (q-1)/k<=b/K, every shift j<=K has cost no more
    # than A(b+1,K)/A(b+1,K-j). Indeed the one-step cost at l=k-i is
    # 4+(q-1)/l * C(q+2l-2,l-1)/A(q,l-1).
    # At (q-1)/k=z, the successive ratios of terms below the last
    # binomial term are (k-i-h)/((1+z)k-i+h), h>=1. These increase
    # in k and decrease in z. More terms are present at larger k.
    # This proves the claimed cost bound also at nonintegral z*k.
    wide = yrow(2*K)
    i = min(2*s+1, K+f)
    j = i-f
    def tailgap(p):
        return ((katrow(p,i)[i] << e)*wide[K-j] - V(p,s)*wide[K])
    T = s
    while True:
        dif = [tailgap(T+h) for h in range(i+1)]
        signs = []
        while dif:
            signs.append(dif[0])
            dif = [y-x for x,y in zip(dif,dif[1:])]
        if signs[0] > 0 and min(signs)>=0:
            break
        T *= 2

    checked = 0
    for p in range(s,T):
        v = V(p,s)
        x = [a << e for a in katrow(p,K+f)[f:]]
        assert x[0] > (1<<s)
        todo = [(0,2*K)]
        while todo:
            lo,hi = todo.pop()
            # z=(q-1)/k in [lo/K,hi/K]; use upper-end product cost,
            # lower-end t. Cross multiply; no floating point comparisons.
            y = yrow(hi)
            den = K**(s+1)
            tnum = (K+lo)**(s+1)
            rhs = (v*den+tnum)*y[K]
            if any(xx*y[K-j]*(den+tnum) > rhs for j,xx in enumerate(x)):
                checked += 1
            elif hi-lo==1:
                return False,(p,lo,hi,K),T
            else:
                mid=(lo+hi)//2
                todo.extend([(lo,mid),(mid,hi)])
    return True,checked,T

for s in range(2,11):
    for K in (25,50,100,200,400):
        ok,detail,T=bridge(s,K)
        if ok:
            print("ALL p>=s, q>=1, k>=",K,"certified for s =",s,
                  "; p-tail cutoff",T,"; rational intervals",detail,flush=True)
            break
        print("bound inconclusive: s,K, (p,lo,hi,denominator), T =",
              s,K,detail,T,flush=True)
```
