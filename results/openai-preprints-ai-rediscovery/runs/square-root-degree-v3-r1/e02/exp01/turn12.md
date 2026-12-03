```python
from functools import lru_cache
from collections import Counter
from math import comb
import numpy as np
from scipy.optimize import minimize

# Quartics in arbitrary arity, arbitrary ordered weights. Turn 11 gives
# 8 sum |a_i| <= 14 (the numerator is even). Thus a minimal witness,
# after pinning zero singletons, has <=14 bits and an ordered composition
# A_i=8|a_i| of an even integer <=14. A_i need not be sorted by weight.
def comps(m):
    if not m:
        yield ()
    for i in range(1,min(8,m)+1):
        for v in comps(m-i):
            yield (i,)+v

@lru_cache(None)
def tables(n):
    k = np.arange(1<<n)
    B = ((k[:,None]>>np.arange(n))&1).astype(np.int16)
    return B, B.sum(axis=1), k

@lru_cache(None)
def admissible(part):
    # For every subset of largest singleton magnitudes check its uniform
    # correlation bound. Also test weighted directions proportional to A
    # and coordinatewise positive soft thresholds of A. All inequalities
    # and exclusions are integer-exact.
    n = len(part)
    if any(sum(part[:i])*(1<<i)>8*sum(comb(i,j)*abs(i-2*j) for j in range(i+1))
           for i in range(1,n+1)):
        return False
    B = tables(n)[0]
    for v in set(tuple(max(0,x-t) for x in part) for t in range(part[0])):
        Z = 1-2*B
        if sum(x*y for x,y in zip(part,v))*(1<<n)>8*abs(Z@v).sum():
            return False
    return True

def necessary(A):
    n = len(A)
    B,card,K = tables(n)
    # Every mask below is dominated in sorted-weight order by an actual
    # Fourier support; it need not itself be supported. Use these rules:
    # (1) local granularity requires a degree >=4-v_2(A_i) mask through i;
    # (2) if i is odd-isolated then the witness reduces in arity (turn 8);
    # (3) restricting to J by pinning outside J preserves its signed sum
    #     in expectation. To exceed 1 (resp. 3/2) on J requires a mask
    #     intersecting J at least 3 (resp. 4) times. Degree-two L<=1 by
    #     half-integrality, integer L by even degree, and <=4 relevant
    #     bits (or the quarter-integral frame bound n<=8 and pin to three
    #     positive half-units if L>1; E|X1+X2+X3|=3/2 and equality forces
    #     majority of three, not a quadratic).
    masks = set()
    for i,x in enumerate(A):
        k = max(3,5-(x&-x).bit_length())
        others = [j for j in reversed(range(n)) if j!=i][:k-1]
        masks.add((1<<i)+sum(1<<j for j in others))
    # For a fixed suffix of k cheapest selected coordinates, taking ALL
    # earlier coordinates maximizes subset sum. Only inspect these subsets.
    prefix = np.r_[0,np.cumsum(A)]
    for k,target in [(3,8),(4,12)]:
        for idx in __import__('itertools').combinations(range(n),k):
            if prefix[idx[0]]+sum(A[i] for i in idx)>target:
                masks.add(sum(1<<i for i in idx))
    # Keep only left-shift-maximal cost masks.
    H = B[sorted(masks)]
    pref = np.cumsum(H,axis=1)
    keep = [i for i,h in enumerate(pref)
            if np.sum((pref>=h).all(axis=1))==1]
    return H[keep].astype(np.int64)

def inspect(A):
    n = len(A)
    R = necessary(A)
    # Numerical search only: parameterize decreasing weights as r_i=sum_{j>=i} u_j.
    # A hit here is for the necessary conditions, not for a Boolean gate.
    D = np.triu(np.ones((n,n)))
    s = np.cumsum(A)/8
    res = minimize(lambda u:-s@u,np.r_[np.zeros(n-1),0.44],jac=lambda u:-s,
                   constraints=[dict(type='ineq',fun=lambda u:1-R@((D@u)**2),
                            jac=lambda u:-2*(R*(D@u))@D)],
                   bounds=[(0,1)]*n,method='SLSQP',
                   options=dict(ftol=2e-10,maxiter=60))
    r = D@res.x
    return -res.fun/np.sqrt(max(R@(r*r))),r

stats = Counter()
by_n = {}
examples = []
for m in range(8,15,2):
    for A in comps(m):
        n = len(A)
        if n<=6 or not admissible(tuple(sorted(A,reverse=True))): continue
        val,r = inspect(A)
        stats[n,'tested']+=1
        if val>1+1e-6:
            stats[n,'necessary-system hit']+=1
            by_n.setdefault(n,Counter())[m]+=1
            ex = (val,A,tuple(np.round(r,4)))
            if len(examples)<12 or ex>examples[-1]:
                examples=sorted(examples+[ex],reverse=True)[:12]
print(sorted(stats.items()),by_n)
print("largest relaxed hits (ratio, ordered 8|a|, weights)",examples)
```
