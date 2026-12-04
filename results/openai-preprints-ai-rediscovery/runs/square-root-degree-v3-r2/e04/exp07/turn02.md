```python
from itertools import product
from math import comb, isqrt
from collections import Counter
import numpy as np

# g_E(y) = E_{z,w} f(y,z,w) chi_E(z,w).  All 2*g_E are integer
# valued, and g_E-g_F is integer valued for distinct E,F (the two
# signs differ on precisely two corners).  An integer-valued cube
# polynomial of degree j has every Walsh coefficient in 2^(-j) Z:
# expand in 0/1 monomials by integer finite differences and substitute.
# Thus when another row has smaller degree (including an absent row),
# the coefficients of g_E itself are in 2^(-j_E) Z.
def gran(J,e):
    return 2**max(0,4-J[e]-int(J[e]==min(J)))

# Exact convex-hull constraint on three singleton numerators with NO
# degree restriction. Write S = sum of m ordinary signs. For integers
# u,v, use the test direction ((u+v)/2,(u-v)/2,1,...,1).
# The two conditional absolute moments given z=w and z=-w separate.
def leg(m,s):
    return min(16*sum(comb(m,i)*abs(m-2*i+t) for i in range(m+1))
               -t*s*2**m for t in range(-m,m+1,2))
legs = {(m,s):leg(m,s) for m in range(6,33) for s in range(-16,17)}

# For ALL weights a minimal-arity winner must still satisfy
# pH+qK+r-min_i(16*b_i) <= 16 sqrt(D). Otherwise one of the
# two signed folds (fold a least ordinary singleton into another)
# wins with one fewer input. Each folded support's cap is <=D.
# Sample weights to get exact necessary conditions for minimality.
h,k = np.array(list(product(range(0,41),repeat=2)),dtype=np.int64).T
PQ = np.array([(p,q) for p in range(1,16) for q in range(1,17-p)])
p,q=PQ.T
phqk=p[:,None]*h+q[:,None]*k
def foldthreshold(rows):
    D=np.maximum.reduce([16*j+a*h*h+b*k*k for a,b,j in rows])
    return ((np.array([isqrt(256*int(d)) for d in D])-phqk)//4).min(axis=1)

# Any convex combination (a,b,c) of the support cap rows gives
# D >= aH²+bK²+c. Cauchy certifies non-wins. Round reciprocals up.
N=8
mult=np.array([(a,b,c,N-a-b-c) for a in range(N+1)
               for b in range(N+1-a) for c in range(N+1-a-b)])
def max_excluded_r(rows):
    V=mult @ np.array(rows+[rows[-1]]*(4-len(rows)))
    V=np.unique(V[np.all(V>0,axis=1)],axis=0)
    S=2**18
    W=(N*S+V-1)//V
    Z=(256*S-p[:,None]**2*W[:,0]-q[:,None]**2*W[:,1])//W[:,2]
    return np.array([isqrt(int(z)) if z>=0 else -1 for z in Z.max(axis=1)])

cnt=Counter()
stages=[set() for _ in range(6)]
examples={}
byd=Counter()
for J in product(range(1,6),range(5),range(5),range(-1,4)):
    j0,j1,j2,j12=J
    if j1<j2: continue
    rows=[(e&1,(e>>1)&1,j) for e,j in enumerate(J) if j>=0]
    deg=max(a+b+j for a,b,j in rows)
    d1=max(a+b+j for a,b,j in rows if a)
    d2=max(a+b+j for a,b,j in rows if b)
    do=max(a+b+j for a,b,j in rows if j)
    gp=max(2**(5-d1),gran(J,1)); gq=max(2**(5-d2),gran(J,2))
    gr=max(2**(5-do),gran(J,0))
    # g_1 - g_2 is integer valued, independent of the other rows.
    gdiff=2**max(0,4-max(j1,j2))
    ix=np.flatnonzero((p%gp==0)&(q%gq==0)&((p-q)%gdiff==0)&
                      ((p>=q) if j1==j2 else True))
    if not len(ix): continue
    ex=max_excluded_r(rows)
    ft=foldthreshold(rows)
    for i in ix:
        P,Q=map(int,PQ[i])
        for R in range(6*gr,35-P-Q,gr):
            if R<=ex[i]: continue
            for m in range(6,R//gr+1):
                u,v=divmod(R//gr,m)
                if P*P+Q*Q+gr*gr*((m-v)*u*u+v*(u+1)**2)>256: continue
                cnt[0]+=1; stages[0].add(J)
                # The odd part of g_empty is linear if j0<=2. It
                # attains R/16 at all-plus, and is bounded by 1.
                if j0<=2 and R>16: continue
                cnt[1]+=1; stages[1].add(J)
                # Apply the reported lower-degree bounds to each
                # Boolean cofactor, then average the ordinary sums.
                if R>(16 if max(J)<=2 else 24 if max(J)<=3 else 34): continue
                if deg<=3 and P+Q+R>24: continue
                cnt[2]+=1; stages[2].add(J)
                if 2*(1<<m)*R > legs[m,P+Q]+legs[m,P-Q]: continue
                cnt[3]+=1; stages[3].add(J)
                if R-gr*u>ft[i]: continue
                cnt[4]+=1; stages[4].add(J)
                byd[deg]+=1
                examples.setdefault(J,(P,Q,R,m))
print("stage: profiles, (profile,p,q,r,m) tuples")
for i in range(5): print(i,len(stages[i]),cnt[i])
print("minimal-arity candidates by degree:",sorted(byd.items()))
print("surviving profiles by j0:",sorted(Counter(J[0] for J in stages[4]).items()))
print("surviving m ranges not assumed symmetric: examples",sorted(examples.items())[:12])
```
