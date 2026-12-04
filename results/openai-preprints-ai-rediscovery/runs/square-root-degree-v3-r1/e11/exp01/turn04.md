```python
from math import comb, gcd, lcm, prod
from itertools import combinations
from functools import cache

# Use ALL nonnegative layer profiles, not just symmetric Boolean gates.
# If c[k] is the number (or nonnegative mass) accepted on layer k, then
# degree <= n-s implies (1+z)^s divides sum c[k] z^k. Equivalently
# sum (-1)^k c[k] k^h = 0 for h=0,...,s-1.
# Extreme rays of this nonnegative cone have exactly s+1 support points:
# Vandermonde independence gives the lower bound and nullity gives the upper.
# Their gaps must be odd, and their masses are absolute barycentric weights.

@cache
def column(n,k):
    # Coefficients of (1+3z)^k (3+z)^(n-k); common scale omitted.
    return tuple(sum(comb(k,i)*comb(n-k,j-i)*3**(i+n-k-j+i)
                     for i in range(max(0,j-n+k),min(k,j)+1))
                 for j in range(n+1))

def circuit(nodes):
    den=[prod(abs(t-u) for u in nodes if t!=u) for t in nodes]
    L=lcm(*den)
    return tuple(L//v for v in den)

def divide(c,s):
    for _ in range(s):
        q=[c[0]]
        for x in c[1:-1]:
            q.append(x-q[-1])
        assert c[-1]==q[-1]
        c=q
    return c

# It suffices to search unpadded cores for the FIRST obstruction at fixed s:
# translating the support or adding unused layers multiplies the attenuated
# numerator by positive linear forms, leaving the number of divisions intact.
for s in range(1,8):
    hit=None
    for n in range(s,26,2):   # total of s odd gaps has parity s
        for mid in combinations(range(1,n),s-1):
            t=(0,)+mid+(n,)
            if any((v-u)%2==0 for u,v in zip(t,t[1:])): continue
            c=circuit(t)
            q=divide([sum(w*column(n,k)[j] for k,w in zip(t,c))
                      for j in range(n+1)],s)
            if min(q)<0:
                # Any Boolean realization of THIS ray is an integer multiple
                # of the primitive masses, so layer capacities are necessary.
                assert gcd(*c)==1
                hit=(n,n-s,t,c,next(j for j,x in enumerate(q) if x<0),
                     all(w<=comb(n,k) for k,w in zip(t,c)))
                break
        if hit: break
    print("gap",s,"first (n,d,layers,masses,negative j,fits capacities)",hit)
```
