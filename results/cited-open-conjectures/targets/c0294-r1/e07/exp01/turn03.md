```python
from fractions import Fraction as F
from functools import cache
from math import comb
import numpy as np
from sympy import symbols, Poly, expand

# For k=2, t in [3,c-1], ignoring all nonedges gives
# S >= t*(c-(t+3)/2)^2. Its derivative has sign (2c-3-3t),
# so its minimum is at an endpoint. Check both endpoints >= 3A/2
# identically for c>=10 by translating c=10+x.
x = symbols("x")
c = 10+x
A = c*(c-1)
for endpoint in (3*(c-3)**2, (c-1)*(c-2)**2/4):
    pol = Poly(expand(4*endpoint-6*A), x)
    assert all(v >= 0 for v in pol.all_coeffs())
    print("4*(endpoint-3A/2) at c=10+x:", pol.as_expr())
# E[4^-degree] <= (5/8)^(2c-2) by AM-GM on Bernoulli factors.
# The union bound for semidegree <=1 is decreasing beyond c=10.
p10 = 160*F(5,8)**18
ratio = F(11,10)*F(5,8)**2
assert p10 < F(1,3) and ratio < 1
print("c>=10: p(10) upper, successive ratio upper:",p10,ratio)

@cache
def tail(m,h):
    fair = F(sum(comb(m,j) for j in range(h+1)),2**m)
    # It suffices to do the extremal-law check when the union bound
    # isn't already 1. The caller handles that shortcut.
    best = F(int(m%2==0 and m//2<=h))
    for ones in range(min(m//2,h)+1):
        for free in range(1,m-ones+1):
            a,b = m-2*ones,2*free
            if 0<a<b:
                num=sum(comb(free,j)*a**j*(b-a)**(free-j)
                        for j in range(min(h-ones,free)+1))
                best=max(best,F(num,b**free))
    assert fair == best,(m,h,fair,best)
    return best

def square4(n,y,m):
    a,b=divmod(y,n)
    return (n-b)*(2*a-m)**2 + b*(2*a+2-m)**2

def score_cuts(c,k):
    n,m,s=c*k,(c-1)*k,k-1
    T=(n-s)//2
    dp=np.full((T+1,s+1),10**7,dtype=np.int32)
    dp[0,0]=0
    for _ in range(c):
        nxt=dp.copy()
        for a in range(min(T,k)+1):
            for b in range(min(s,k-a)+1):
                dest=nxt[a:,b:]
                np.minimum(dest,dp[:T+1-a,:s+1-b]+comb(a,2)+a*b,out=dest)
        dp=nxt
    rows=[]
    for t in (1,*range(3,T+1)):
        cap=comb(t,2)+s*t-int(dp[t,s])
        z=n*m//2
        score=min(F(square4(t,y,m)+square4(n-t,z-y,m),4)
                  for y in {min(cap,t*m//2),min(cap,(t*m+1)//2)})
        # On this cut some original semidegree is <= floor(cap/t).
        rows.append((score,cap//t,t))
    return rows

def assess(c,k):
    n,m=c*k,(c-1)*k
    A=F(n*m,4)
    rows=score_cuts(c,k)
    # For successive candidate cut scores D:
    # if every selection fails, {S<D} implies a cut with score <D,
    # hence a root with semidegree <= the largest h on those cuts.
    # Integrate these upper CDF bounds to lower-bound E[S].
    scores=sorted({b for b,h,t in rows})
    lb=scores[0]
    steps=[]
    for a,b in zip(scores,scores[1:]):
        h=max(h for d,h,t in rows if d<b)
        if 2*n*sum(comb(m,j) for j in range(h+1))>=2**m:
            break
        p=2*n*tail(m,h)
        lb+=(b-a)*(1-p)
        steps.append((b,h,p))
    return A,lb,steps

print("Nested cut-score accounting: c k | A | all-fail lower minus A | useful layers")
for c,ks in [(5,[*range(2,25),26]),(6,range(2,10)),(7,range(2,7)),
             (8,range(2,5)),(9,[2])]:
    passed=[]
    failed=[]
    for k in ks:
        A,lb,steps=assess(c,k)
        (passed if lb>A else failed).append(k)
        if k<=4 or c!=5 or (k in (10,24,26)):
            print(c,k,"|",A,"|",lb-A,"|",[(str(b),h) for b,h,p in steps][:12])
    print("c =",c,"certified:",passed,"inconclusive:",failed)
```
