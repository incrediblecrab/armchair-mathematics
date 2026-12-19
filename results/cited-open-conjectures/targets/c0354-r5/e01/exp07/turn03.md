```python
from math import comb
from fractions import Fraction as F
from collections import Counter
import sympy as sy

# A uniform marginal bound for d=1, independent of both private parameters.
# Write m=t+2r, E(m,t)=2^-m [C(m,r+1)-C(m,r)].
# A seed of probability a has marginal w(m,t)+a*E(m,t):
# its gain and loss rectangles are complementary images of each other.
# Adding two coordinates to the Katona block instead gains E(m,t)/4.
# The ratio E(m+2,t)/E(m,t) is minimal at t=2 for fixed r.
r,z = sy.symbols('r z', nonnegative=True)
t = z+2
ratio = (2*r+t+2)*(2*r+t+1)/(4*(r+2)*(r+t+1))
def nonnegative_polynomial(expr):
    num,den = sy.cancel(expr).as_numer_denom()
    for poly in (num,den):
        assert all(c>=0 for c in sy.Poly(poly,r,z).coeffs())
nonnegative_polynomial(ratio-ratio.subs(z,0))
nonnegative_polynomial(sy.diff(ratio.subs(z,0),r))
# Consequently every successive gain relative to E(m,t) is at least
# its value starting from m=t=2. Exact worst-case coordinate budgets:
def cap(e):
    m = 2+e
    return 1-2*F(comb(m,m//2),2**m)
caps = [(e,cap(e)) for e in (2,4,6,8)]
print("extra coordinates and guaranteed marginal capacities:",caps)

# All admissible seed rectangles are intersecting, hence have probability
# <=1/2. Thus e=8 always suffices; s>=16 disposes of every d=1 pair
# for all t,p,q and private sizes by Harris and a disjoint allocation.
assert caps[-1][1] >= F(1,2)

# Strengthen the small-shared-dimension certificate using the negative
# cross term. Normalize each private profile by its E. Its entries are
# Z+(1+C)*1_S-C*1_{-S}, where C=(r+1)/(t-1), Z=w/E.
# The binomial tail geometric bound gives Z<=C*(1+C):
#   sum_{i<=r} C(m,i)/C(m,r) <= (r+t+1)/(t+1) <= 1+C.
nonnegative_polynomial(1+(r+1)/(t-1)-(r+t+1)/(t+1))

# Let a,b be seed probabilities, L=P(S intersect -D), U=P(S intersect D).
# Exact normalized joint size:
# ZZ' + a*Z' + b*Z + L -(C+C'+2CC')*(U-L).
# In particular the penalty multiplier is >= 2*min(Z,Z').
# For each ordering of Z,Z', try one fixed disjoint allocation with marginal
# increments A,B. If Z<=Z', a sufficient certificate is
# A>=a, A+B+2*(U-L)>=a+b, AB>=L. Swap A>=a to B>=b if Z'>=0 is smaller.
# Alternatively, marginal domination of both sides suffices by Harris.
counts=Counter()
miss=Counter()
examples={}
for s in range(2,16):
    for u in range(1,s//2+1):
        v=s-u
        traces=[(i,j,comb(u,i)*comb(v,j)) for i in range(u+1) for j in range(v+1)]
        seeds=[(h,k) for h in range(u+1) for k in range(v+1)
               if max(0,2*h-u)+max(0,2*k-v)>=2]
        alloc=[(cap(e),cap(s-s%2-e)) for e in range(0,s-s%2+1,2)]
        for idx,(h,k) in enumerate(seeds):
            a=F(sum(w for i,j,w in traces if i>=h and j>=k),2**s)
            for H,K in seeds[idx:]:
                positive=(min(h,k,H,K)>0)
                label='both genuinely two-block' if positive else 'other'
                key=(s,label)
                counts[key]+=1
                if (not h or not H) and (not k or not K):
                    continue
                b=F(sum(w for i,j,w in traces if i>=H and j>=K),2**s)
                if any(A>=a and B>=b for A,B in alloc):
                    continue
                L=F(sum(w for i,j,w in traces if i>=h and j>=k and u-i>=H and v-j>=K),2**s)
                U=F(sum(w for i,j,w in traces if i>=max(h,H) and j>=max(k,K)),2**s)
                assert U>=L
                viable=[(A,B) for A,B in alloc if A+B+2*(U-L)>=a+b and A*B>=L]
                if any(A>=a for A,B in viable) and any(B>=b for A,B in viable):
                    continue
                miss[key]+=1
                examples.setdefault(key,(u,v,(h,k),(H,K),a,b,L,U))
print("s: unresolved / total unordered pairs (genuinely two-block, other)")
for s in range(2,16):
    print(s,[(miss[s,k],counts[s,k]) for k in ('both genuinely two-block','other')])
print("representative residuals",examples)
print("finite residuals count",sum(miss.values()))
```
