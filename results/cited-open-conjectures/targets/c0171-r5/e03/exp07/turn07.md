```python
from math import isqrt
from fractions import Fraction
from functools import cache
import numpy as np

# Test the remaining cube case, with ANY number of chains and copies.
# Pick one saturated chain and its complements. At every k<=d/2 its
# two k-sets A,B are disjoint. If these are the ONLY k-sets present,
# the only (d-k)-sets are their complements. Every proper label lies
# on a saturated chain. Below k it lies in A or B; from k to d-k it
# contains A and avoids B or vice versa; above d-k use complements.
# No proper same-label or Hamming-one edge crosses these two channels:
# each rank transition must be nested. Turn 6 covers this case.
# Otherwise EVERY proper rank has at least three distinct labels.
#
# Reserve three different labels per internal rank, one vertex per label,
# and one vertex at each endpoint. All other vertices are "extras", even
# if their labels are new. No deletion and no protected edges are needed.
# At rank i a closed label neighborhood meets at most 1+u_i reserved
# vertices, where u_i=min(i,b[i-1])+min(d-i,b[i+1]), b=(1,3,...,3,1).
# The maximum degree at a vertex OR any neighbor is therefore at most
# M=m_i+c+z, where m_i=max(u_j: |j-i|<=1), c=extras here and z=extras
# at other ranks within two. For both endpoint degrees in [1,M],
# 1/sqrt(ab)=(1/a+1/b)*sqrt(ab)/(a+b) >= (1/a+1/b)*f(M),
# f(M)=sqrt(M)/(1+M). Summing directed incidences gives a rank's
# contribution to R (NOT 2R) >= (b_i+c)*f(m_i+c+z).
#
# Transfer phi(c)=p/1000*(sqrt(1+c)-1) to each other rank within two.
# Transfers cancel and incoming transfers total >=phi(z). Compute sharp
# enough rational lower bounds on each rank, then sum them.
S=10**7
Q=1000*S
C,Z=256,65536
def rt(x): return isqrt(x*S*S)
def up(x): return isqrt(x*S*S-1)+1
def ranks(d):
    b=[1]+[3]*(d-1)+[1]
    u=[min(i,b[i-1] if i else 0)+min(d-i,b[i+1] if i<d else 0)
       for i in range(d+1)]
    return [(v,max(u[max(0,i-1):i+2]),min(2,i)+min(2,d-i))
            for i,v in enumerate(b)]
ds=range(3,25)
types=sorted(set(t for d in ds for t in ranks(d)))
ends=list(range(129))
while ends[-1]<Z: ends.append(min(Z,ends[-1]+max(1,ends[-1]//256)))
zl=np.array(ends[:-1],dtype=np.int64)
zu=np.array(ends[1:],dtype=np.int64)-1
cs=np.arange(C,dtype=np.int64)[:,None]
fs=np.array([rt(x)//(1+x) for x in range(Z+C+8)],dtype=np.int64)
L=np.array([rt(1+int(x))-S for x in zl],dtype=np.int64)
U=np.array([up(1+i)-S for i in range(C)],dtype=np.int64)[:,None]
base={(b,m):1000*(b+cs)*fs[m+cs+zu] for b,m,s in types}

def lb(p):
    # For c>=256, t=sqrt(1+c), u=sqrt(1+z)/t. Since f(x)>=1/sqrt(x+3),
    # contribution >= t*(1/sqrt(1+u^2+7/257)+p/1000*(u-s))+(s-1)*p/1000.
    # Check u intervals exactly. Beyond u=8 drop the reciprocal.
    H=256
    bracket=min([1000*isqrt(S*S*257*H*H//(264*H*H+257*(i+1)**2))
                 +p*(i*S//H-4*S) for i in range(8*H)]+[4*p*S])
    if bracket<=0: return {}
    large=16*bracket  # discard positive constant
    far=p*(rt(1+Z)-S)-4*p*(up(C)-S)
    return {t:min(large,far,int((base[t[:2]]+p*L-t[2]*p*U).min())) for t in types}

def profile(bound,d):
    return sum(bound[t] for t in ranks(d))-d*Q
best={}
for p in range(115,186):
    B=lb(p)
    if not B: continue
    for d in ds:
        z=profile(B,d)
        if d not in best or z>best[d][0]: best[d]=(z,p,B)
print("certified lower bounds for R-d (numerator, denominator",Q,"):")
print([(d,best[d][:2]) for d in range(3,16)])
_,p,B=best[24]
print("large-d p, certified site bounds",p,sorted(B.items()))
inc=B[3,6,4]-Q
print("d=24 margin numerator",profile(B,24),"increment per dimension",inc)
assert all(sorted(ranks(d)+[(3,6,4)])==sorted(ranks(d+1)) for d in range(8,25))
assert inc>0 and profile(B,24)>0

# For small inconclusive dimensions, q<=d^2-(3d-1) or R>=sqrt(n-1)>=d.
# Condition on q. For c fixed the directed local bound is evaluated at
# every integer 0<=z<=q-c. Min-plus convolution enforces sum(c_i)=q.
def finite(d):
    sites=ranks(d)
    maxq=d*d-sum(b for b,m,s in sites)
    @cache
    def table(t,p):
        b,m,s=t
        return [[min(1000*(b+c)*int(fs[m+c+z])+p*(rt(1+z)-S)-s*p*(up(1+c)-S)
                     for z in range(q-c+1)) for c in range(q+1)] for q in range(maxq+1)]
    margin=[]
    for q in range(maxq+1):
        win=-10**30
        for p in (0,120,140,155,165,180):
            dp=[0]+[10**30]*q
            for i,t in enumerate(sites):
                v=table(t,p)[q]
                dp=[min(dp[j-c]+v[c] for c in range((0 if i==d else j)+1))
                    for j in range(q+1)]
            win=max(win,dp[q]-d*Q)
        margin.append(win)
    print("q-conditioned d,maxq,worst q,margin numerator",
          d,maxq,margin.index(min(margin)),min(margin),flush=True)
    return min(margin)
bad=[]
for d in ds:
    if best[d][0]<=0 and finite(d)<0: bad.append(d)
print("unexcluded dimensions of nonseparated cube template (d<=2 has no such supports):",bad)
```
