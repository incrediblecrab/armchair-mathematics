```python
from functools import cache
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np

# Seek one separator certificate for the same two-sum construction without
# ground-set size cutoffs. Compress a wing by sampling an off-p triple T:
# a = |cl(T+p)|-1; choose e outside cl(T+p); b = |cl(T+e)|.
# Write N = n-1. In a homogeneous (a,b) cell, the effective numbers
# of p-spanning and ordinary deletion hyperplanes respectively are
# P = [a>3] C(N,3)/C(a,3), Q = C(N,3)(N-a)/(4 C(b,4)).
# Weight cells by the probability of (a,b) under the two choices above.
# For flags through an ordinary hyperplane and a specified triple type,
# Q*C(b,3) accounts for each incidence (T,H) of that type exactly:
# each such H was sampled by b-3 possible e's.

U = [tuple((-1)**i * comb(d-i,i) for i in range(d//2+1)) for d in range(10)]
# A basis wing has t formal points, their subsets, optionally one rank-4
# node above them, and a rank-5 top. These are chain-count basis elements,
# not asserted to be matroids. Only t<=3 is needed by binomial inversion.
basis = [(bad,h,t) for bad in (0,1)
         for h in (("none","N","P") if bad else ("none","N")) for t in range(4)]
K = len(basis)

def model(bad,h,t):
    L = []
    for r in range(t+1):
        L.append((r,False,not (bad and r==3),tuple((i,comb(r,i)) for i in range(r+1))))
    low = list(L[-1][3])
    if h != "none":
        low.append((len(L),1))
        L.append((4,h=="P",h=="P",tuple(low)))
    low.append((len(L),1))
    L.append((5,True,True,tuple(low)))
    return L

def gamma(L,R):
    A = {}
    for i,(r,s,c,sub) in enumerate(L):
        for j,(t,u,v,lo) in enumerate(R):
            if (s and not v) or (u and not c):
                continue
            k = r+t-int(s and u)
            if k == 0:
                A[i,j] = (0,(1,))
                continue
            last = int((i,j)==(len(L)-1,len(R)-1))
            out = [0]*((k-last)//2+1)
            for a,na in sub:
                for b,nb in lo:
                    w = A.get((a,b))
                    if w is None:
                        continue
                    q,f = w
                    d = k-q
                    assert d>0
                    mult = na*nb*(1 if d%2 else -1)
                    for l,fl in enumerate(f):
                        for m,um in enumerate(U[d-last]):
                            out[l+m] += fl*um*mult
            A[i,j] = (k,tuple(out))
    return A[len(L)-1,len(R)-1][1]

L = [model(*item) for item in basis]
M = np.zeros((5,K,K),dtype=object)
for i in range(K):
    for j in range(i+1):
        M[:,i,j] = M[:,j,i] = gamma(L[i],L[j])

def denominator(a,b):
    return 4*comb(a,3)*comb(b,4)

def vector(a,b,N):
    bad = int(a>3)
    den = denominator(a,b)
    # Numbers of chains, scaled by den, by largest small rank k and by
    # hyperplane tag. Smaller ranks contribute universal binomial factors.
    P = [bad*4*comb(b,4)*comb(N,3)*comb(a,k) for k in range(4)]
    Q = [comb(a,3)*comb(N,3)*(N-a)*comb(b,k) for k in range(4)]
    D = [den*comb(N,k)-P[k]-Q[k] for k in range(4)]
    v = []
    for mode,h,t in basis:
        f = {"P":P,"N":Q,"none":D}[h]
        v.append(sum((-1)**(k-t)*comb(k,t)*f[k] for k in range(t,4)) if mode==bad else 0)
    return np.array(v,dtype=object)

def single(h,o,on):
    N = h+o-1
    w = Fraction(comb(h-1,3),comb(N,3)) if on else Fraction(0)
    return (w/denominator(h-1,4))*vector(h-1,4,N) + ((1-w)/denominator(3,4))*vector(3,4,N)

for b,c,expected in [(0,0,(325,110311,2003420,4821691,937945)),
                     (1,0,(310,104685,1892043,4532645,877785)),
                     (0,1,(290,97063,1750174,4187636,810320)),
                     (1,1,(276,91893,1649444,3931352,758161))]:
    assert tuple(single(5,2,b) @ m @ single(6,2,c) for m in M)==expected
print("independent chain-profile reconstruction matches all four full seed gammas",flush=True)

# For a=3 one needs N>=b+1 since p is not a coloop.
# For a>=4 the two hyperplanes intersect exactly in T, so N>=a+b-3.
# After clearing denominators each wing vector has total degree <=10 in
# the free parameters. Compute every coefficient in the binomial basis.
@cache
def node(mode,i,j,k):
    a = 4+i if mode else 3
    b = 4+j
    N = a+b-3+k+int(not mode)
    return vector(a,b,N)

rows,info = [],[]
for mode in (0,1):
    for i in range(11 if mode else 1):
        for j in range(11-i):
            for k in range(11-i-j):
                row = np.zeros(K,dtype=object)
                for u,v,w in product(range(i+1),range(j+1),range(k+1)):
                    row += ((-1)**(i+j+k-u-v-w)*comb(i,u)*comb(j,v)*comb(k,w))*node(mode,u,v,w)
                if any(row):
                    rows.append(row)
                    info.append((mode,i,j,k))
X = np.array(rows,dtype=object)
G = np.array([(X @ m) @ X.T for m in M],dtype=object)
print("nonzero Newton wing vectors:",len(rows),flush=True)

# Endpoint and rational-probe signs are certified coefficientwise, with
# strict sign in the constant term of every pair of mode polynomials.
probes = [("0",0,1),("LC",1,0)] + [(str(-Fraction(2)**e),
          (-Fraction(2)**e).numerator,(-Fraction(2)**e).denominator) for e in range(-12,5)]
groups = {
    "single hyperplane, unbounded sizes": [i for i,(_,a,b,d) in enumerate(info) if b==0],
    "graph hyperplane sizes, unbounded N": [i for i,(_,a,b,d) in enumerate(info) if a==0 and b<=1],
    "arbitrary pointed paving cells": list(range(len(info)))
}
for label,idx in groups.items():
    base = [i for i in idx if info[i][1:]==(0,0,0)]
    assert len(base)==2
    good = []
    for name,p,q in probes:
        signvals = sum(p**k*q**(4-k)*G[k] for k in range(5))
        v = signvals[np.ix_(idx,idx)]
        z = signvals[np.ix_(base,base)]
        if v.min()>=0 and z.min()>0:
            good.append((name,"+",int(z.min())))
        if v.max()<=0 and z.max()<0:
            good.append((name,"-",int(-z.max())))
    print(label, "certified (probe,sign,min signed base coefficient):",good,flush=True)
```
