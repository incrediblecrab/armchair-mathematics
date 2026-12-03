```python
from math import comb, gcd, isqrt
from fractions import Fraction as F
from functools import reduce, lru_cache
from collections import defaultdict

# Rectangular coarse seeds without a 2^(Q+1) row alphabet. Choose a
# common prime stride just below p/(K+1), with p the smaller fine block.
# Write R=q/p and w=t²/R, so the two blocks have relative variance w:1.
# The CLT envelope and the two fine axis bounds restrict any asymptotic
# hit to 11/20 <= w <= 20/11. Coarse grids have at least K+1 and Q+1
# points with Q=floor((K+1)R)-1. With the .64 buffer, a nonadditive
# coarse table needs a highest varying small-axis Newton order j>=1
# and a nonconstant order-j coefficient sequence of degree e satisfying
#   e <= (K+1)R * (.64 + (.64-j/(K+1))*w).
# Its alphabet is often much smaller than the l1 norm of the stencil.

pr=[r for r in range(2,30001) if all(r%i for i in range(2,isqrt(r)+1))]

@lru_cache(None)
def classes(K):
    groups=defaultdict(set)
    for mask in range(1<<(K+1)):
        v=[mask>>i&1 for i in range(K+1)]
        a=[]
        while v:
            a.append(v[0])
            v=[y-x for x,y in zip(v,v[1:])]
        for j in range(1,K+1):
            groups[j,tuple(a[j+1:])].add(a[j])
    out=defaultdict(set)
    for (j,key),B in groups.items():
        if len(B)<2:
            continue
        a=min(B)
        g=reduce(gcd,(b-a for b in B))
        # Affine normalization preserves degree and integer Newton values.
        B=tuple(sorted((b-a)//g for b in B))
        out[j].add(min(B,tuple(B[-1]-v for v in reversed(B))))
    return out

@lru_cache(None)
def forbidden(Q,d,B):
    if d<1 or d*len(B)<Q+1:
        return True
    if d>=Q:
        return False
    if len(B)==2:
        # Modulo a prime r>d+1, each r-window has 0 or r ones.
        return any(d+1<r<=Q+1 for r in pr[:Q+1])
    # Gram norm of the leading integer Newton coefficient. Norm ratio
    # at degree e+1 vs e is (Q+e+2)(Q-e)/(4(2e+1)(2e+3)), decreasing.
    # Split off low degrees e <= e0 with d*|B| < Q+1. For the others
    # compare the orthogonal norm to the centered range bound.
    emin=(Q+len(B))//len(B)
    def gram(e):
        return 4*comb(Q+e+1,2*e+1)>(Q+1)*B[-1]**2*comb(2*e,e)
    if Q<1200 and gram(emin) and gram(d):
        return True
    # An r-period modulo a prime lifts whenever reduction is injective
    # on this particular alphabet (r need not exceed B's diameter).
    periods=[]
    for r in pr:
        if r>Q:
            break
        s=r
        while s<=d:
            s*=r
        if s<=Q and len(B)<=r and (r>B[-1] or len({b%r for b in B})==len(B)):
            periods.append(s)
    periods.sort()
    if len(periods)>=2:
        r,s=periods[:2]
        if Q-s+1+min(r,Q-s+1)>=d:
            return True
    return False

@lru_cache(None)
def seed(K,Q,wlo,whi,Rhi):
    if Q<1:
        return False
    for j,family in classes(K).items():
        a=F(16,25)
        b=a-F(j,K+1)
        v=(K+1)*Rhi*(a+b*(whi if b>0 else wlo))
        d=v.numerator//v.denominator
        if any(not forbidden(Q,d,B) for B in family):
            return False
    return True

for K in range(2,14):
    cs=classes(K)
    print("K",K,"(varying order, max normalized diameter, max alphabet size):",
          [(j,max(B[-1] for B in cs[j]),max(map(len,cs[j]))) for j in sorted(cs)],
          flush=True)

# Search continuous aspect ratios in dyadic bands at a few resolutions.
# Lower endpoint bounds Q, upper endpoint bounds the gain cutoff. The
# seed may use a different K in each orientation/weight subinterval.
def test(lo,hi):
    unresolved=[]
    for l,h in zip(ws,ws[1:]):
        if not any(seed(K,int((K+1)*lo)-1,l,h,hi)
                   for K in (4,3,5,6,7,8,2,9,10,11,12,13)):
            unresolved.append((l,h))
    return unresolved

ws=[F(11,20),F(2,3),F(4,5),F(1),F(5,4),F(3,2),F(20,11)]
for low,high,step in [(1,5,F(1,8)),(5,20,F(1,4)),(20,50,F(1,2)),
                      (50,100,F(1)),(100,300,F(4)),(300,1000,F(20))]:
    r=F(low)
    runs=[]
    while r<high:
        s=min(r+step,F(high))
        bad=test(r,s)
        if not bad:
            if runs and runs[-1][1]==r:
                runs[-1]=(runs[-1][0],s)
            else:
                runs.append((r,s))
        r=s
    print("aspect band",low,high,"fully certified closed intervals",
          [(str(x),str(y)) for x,y in runs],flush=True)

# Eventual fixed R coverage uses the 2/3 large-axis degree lower bound
# for a fixed alphabet (1 for binary), and exact small-axis row classes.
for l,h in zip(ws,ws[1:]):
    winners=[]
    for K in range(2,14):
        good=True
        for j,cs in classes(K).items():
            b=F(16,25)-F(j,K+1)
            need=F(16,25)+b*(h if b>0 else l)
            have=F(1) if all(len(B)==2 for B in cs) else F(2,3)
            if have<=need:
                good=False
        if good:
            winners.append(K)
    print("asymptotic aspect seed, variance ratio",l,h,"widths",winners,flush=True)
```
