```python
from fractions import Fraction as F
from functools import cache
from itertools import accumulate
from math import comb
import numpy as np

def sq4(n, v, m):
    q, j = divmod(v, n)
    return (n-j)*(2*q-m)**2 + j*(2*q+2-m)**2

def layers(c, k):
    n, m, s = c*k, (c-1)*k, k-1
    T = (n-s)//2
    dp = np.full((T+1, s+1), 10**8, dtype=np.int64)
    dp[0,0] = 0
    for _ in range(c):
        nxt = dp.copy()
        for a in range(min(T,k)+1):
            for z in range(min(s,k-a)+1):
                dest = nxt[a:,z:]
                np.minimum(dest, dp[:T+1-a,:s+1-z]+comb(a,2)+a*z, out=dest)
        dp = nxt
    rows = []
    for t in (1,*range(3,T+1)):
        cap = comb(t,2)+s*t-int(dp[t,s])
        l = min(sq4(t,y,m)+sq4(n-t,n*m//2-y,m)
                for y in {min(cap,t*m//2),min(cap,(t*m+1)//2)})
        rows.append((l,cap//t))
    scores = sorted({l for l,h in rows})
    return scores[0], [(b,b-a,max(h for l,h in rows if l<b))
                       for a,b in zip(scores,scores[1:])]

# Fill the k=25 gap with the same cut certificate, independently of
# any prior Hamiltonicity-only cutoff.
def fair_max(m,h):
    f = F(sum(comb(m,j) for j in range(h+1)),2**m)
    for o in range(h+1):
        for v in range(1,m-o+1):
            a,b = m-2*o,2*v
            if 0<a<b:
                assert sum(comb(v,j)*a**j*(b-a)**(v-j)
                           for j in range(min(h-o,v)+1))*f.denominator <= b**v*f.numerator
    return f

for k in (15, 25, 26):
    n,m = 5*k,4*k
    lb, steps = layers(5,k)
    used = []
    for b,g,h in steps:
        if lb>n*m:
            break
        p = min(1,2*n*fair_max(m,h))
        lb += g*(1-p)
        used.append((F(b,4),h))
    print("uniform (5,%d)"%k,"layers",used,"margin",(lb-n*m)/4,flush=True)
    assert lb>n*m

# Finite-r replay for the still-open class counts: for each target level
# D, a failed selection costs at least D under the nonnegative statistic
# 4S + sum_{b<=D} (b-a) N_{semidegree<=h_b}.
# Use the SAME exact root law for both the variance and every tail.
def conv(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                v[i+j]+=x*y
    return v

def assess(k,r,base,steps):
    n,m=5*k,4*k
    den=comb(r,k)**4
    factors=[[comb(d,j)*comb(r-d,k-j) if j<=d and k-j<=r-d else 0
              for j in range(k+1)] for d in range(r+1)]
    @cache
    def pair(a,b):
        return conv(factors[a],factors[b])
    targets=[base]+[b for b,g,h in steps]
    worst=[0]*len(targets)
    profiles=0
    for a in range(r//2+1):
        for b in range(a,r+1):
            for c in range(max(b,r-a-b), min(r,(2*r-a-b)//2)+1):
                d=2*r-a-b-c
                assert a<=b<=c<=d<=r
                # Root reversal has the same semidegree and square score.
                if (a,b,c,d)>(r-d,r-c,r-b,r-a):
                    continue
                profiles+=1
                pmf=conv(pair(a,b),pair(c,d))
                assert sum(pmf)==den
                sem=[0]*(m//2+1)
                for j,v in enumerate(pmf):
                    sem[min(j,m-j)]+=v
                cum=list(accumulate(sem))
                cost=n*sum(v*(2*j-m)**2 for j,v in enumerate(sem))
                worst[0]=max(worst[0],cost)
                for i,(D,g,h) in enumerate(steps,1):
                    cost+=n*g*cum[min(h,m//2)]
                    worst[i]=max(worst[i],cost)
    p,D=min((F(w,den*D),D) for w,D in zip(worst,targets))
    return p,F(D,4),profiles

print("Finite-r score test (no sampling):")
for k in range(3,9):
    base,steps=layers(5,k)
    ok,inc=[],[]
    count=0
    for r in range(k,41):
        p,D,num=assess(k,r,base,steps)
        count+=num
        (ok if p<1 else inc).append((r,p,D))
    print("k",k,"certified r",[r for r,p,D in ok],
          "last success",ok[-1] if ok else None,
          "first inconclusive",inc[0] if inc else None,
          "root profiles up to reversal",count,flush=True)
```
