```python
from fractions import Fraction as F
from functools import cache
from math import comb
import numpy as np

@cache
def tail(m, h):
    # A CDF maximizer with the fewest interior Bernoulli parameters has
    # only one interior value: at fixed pair sum the CDF is affine in
    # the pair product. Enumerate deterministic ones and free trials.
    best = F(int(m % 2 == 0 and m//2 <= h))
    for ones in range(min(h, m//2) + 1):
        for free in range(1, m-ones+1):
            a, b = m-2*ones, 2*free
            if 0 < a < b:
                best = max(best, F(sum(comb(free,j)*a**j*(b-a)**(free-j)
                                       for j in range(min(free,h-ones)+1)), b**free))
    assert best == F(sum(comb(m,j) for j in range(h+1)), 2**m)
    return best

def square4(n, x, m):
    d, j = divmod(x, n)
    return (n-j)*(2*d-m)**2 + j*(2*d+2-m)**2

def certificate(c, k):
    n, m, s = c*k, (c-1)*k, k-1
    T = (n-s)//2
    # In a class let a vertices lie in the end component and b in the
    # separator. C(a,2)+a*b potential contributions to its degree sum
    # are absent. Minimize this loss jointly over all class occupancies.
    dp = np.full((T+1,s+1), 10**7, dtype=np.int32)
    dp[0,0] = 0
    for _ in range(c):
        nxt = dp.copy()
        for a in range(min(k,T)+1):
            for b in range(min(k-a,s)+1):
                dest = nxt[a:,b:]
                np.minimum(dest, dp[:T+1-a,:s+1-b]+comb(a,2)+a*b, out=dest)
        dp = nxt
    bounds = {}
    internal_only = {}
    for t in (1,*range(3,T+1)):
        q,j = divmod(t,c)
        internal = (c-j)*comb(q,2)+j*comb(q+1,2)
        assert internal <= dp[t,s] < 10**7
        for loss, out in [(internal, internal_only), (int(dp[t,s]), bounds)]:
            cap = comb(t,2)+s*t-loss
            total = n*m//2
            out[t] = min(F(square4(t,x,m)+square4(n-t,total-x,m),4)
                         for x in {min(cap,t*m//2), min(cap,(t*m+1)//2)})
    A, B = F(n*m,4), bounds[1]
    D = min(bounds[t] for t in bounds if t != 1)
    p = min(F(1),2*n*tail(m,s))
    lb = D-max(0,D-B)*p
    return A,B,D,p,lb,bounds,internal_only

print("k=2: c | E upper | singleton | size:cut score | p upper | all-fail lower | good probability lower")
for c in range(5,16):
    A,B,D,p,lb,cuts,_ = certificate(c,2)
    print(c,A,B," ".join(f"{t}:{x}" for t,x in cuts.items() if t!=1),
          p,lb,max(0,(lb-A)/D),sep=" | ")
    if c == 6:
        assert (A,B,list(cuts.values()),p,lb) == (30,20,[20,36,40,36],F(33,128),F(255,8))

print("\nLarger k: c k | A | B | D (minimizing sizes) | D ignoring separator nonedges | p upper | all-fail minus A")
for c,ks in [(5,[*range(3,25),26]),(6,range(3,10)),(7,range(3,7)),(8,[3,4])]:
    for k in ks:
        A,B,D,p,lb,cuts,old = certificate(c,k)
        print(c,k,"|",A,"|",B,"|",D,[t for t in cuts if t!=1 and cuts[t]==D],
              "|",min(x for t,x in old.items() if t!=1),"|",p,"|",lb-A)
```
