```python
from math import isqrt
from collections import Counter

# Independent closure audit. Use no prior kernel cutoffs, no atlas, no
# convex hull, and no rounded radicals in the global row test. Also try
# the simpler ceiling M<11/2: a long terminal trim saves >=1/2, and
# 9/(2 sqrt(6))+3/(2 sqrt(2))<3, so 5A+L<11/2.
#
# Even M<6 implies n<512: with alpha=D/n the path-window lemma gives
# n < 7M + sqrt(10 M^3 alpha^2(1-alpha)n) < 42+18 sqrt(n).
assert (512-42)**2 > 18**2*512
assert 40*6**3 <= 18**2*27

def joint(n,d,r,k,A,B):
    # Exclude if n f_k(a,d) >= 2r+k A/B for EVERY 1<=a<=d.
    # All quantities squared here are nonnegative.
    p, q = (n*B)**2, (2*r*B+k*A)**2
    return all(p*(2*a*d+k*(a+d))**2 >= q*a*d*(a+d)**2
               for a in range(1,d+1))

def screen(A,B):
    residual = []
    counts = Counter()
    for n in range(3,512):
        for d in range(3,n):  # paths and cycles have D<=2
            rlo = max(isqrt(n-1)+1, n*n*B//(2*d*A)+1)
            for r in range(rlo,(n-d+2)//2+1):
                e = n-d-2*r+2
                w = max(0,2*r-7)
                tot = min(w*d,5*w+10*e)
                if w and B*((n-w)*tot+d*w*w) >= A*d*tot:
                    continue
                if not w and B*n >= A*d:
                    continue
                counts["passed M window"] += 1
                if any(joint(n,d,r,k,A,B) for k in (2,1,0)):
                    continue
                counts["passed joint"] += 1
                residual.append((n,d,r))
    return counts,residual

def leaf_screen(n,d,r):
    # Exact upper bound for S using only p<=n-2r+2 and m<=floor(nD/2).
    # If L/H <= 1/sqrt(d) and 1/sqrt(2) <= J/H:
    # H^2 S <= p*((H-L)^2-(J-L)^2) + m*(J-L)^2.
    H = 10**6
    L = isqrt(H*H//d)
    J = isqrt(H*H//2)+1
    y = n-2*r
    return (y+2)*((H-L)**2-(J-L)**2)+(n*d//2)*(J-L)**2 <= y*H*H

for A,B in [(521,100),(21,4),(11,2),(6,1)]:
    counts,ts = screen(A,B)
    rem = [t for t in ts if not leaf_screen(*t)]
    print("M ceiling", (A,B), "counts", dict(counts))
    print("Before S:",ts if len(ts)<=24 else (len(ts),ts[:4],ts[-4:]))
    print("After S:",rem if len(rem)<=24 else (len(rem),rem[:4],rem[-4:]),flush=True)
```
