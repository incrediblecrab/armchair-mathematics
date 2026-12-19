```python
from math import comb, lcm
from fractions import Fraction
from functools import cache
from collections import Counter
import numpy as np
from scipy.optimize import linprog

@cache
def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

@cache
def L(n, j):
    return sum(C(n, i) for i in range(min(n, j) + 1))

# Each matrix entry (a,b) counts completions in which a specified set of a
# additional private holes and b additional private ones are the only errors
# on the new points. Multiplicities at p=p0+i,q=q0+j are C(i,a)C(j,b).
@cache
def basis(w, k, s, r, kind):
    def entry(a):
        j = k-r-a
        if kind == 0: return L(w,j-1)
        if kind == 1: return C(w,j)
        if kind == 2: return -C(w-k+s,j)
        return int(a==0)
    return np.array([entry(a) for a in range(k)],dtype=object)

def coefficients(k,l,c,p0,q0):
    x,y,full = 1,1<<(c-1),(1<<c)-1
    se,sf = min(k,c-1),min(l,c-1)
    e,f = ((1<<se)-1)<<1, ((1<<sf)-1)<<(c-1-sf)
    u,v = p0+2*k-1-c,q0+2*l-1-c
    left = ((0,0),(x,0),(x,e),(e,full^e))
    right = ((0,0),(0,y),(f,y),(full^f,f))
    A,B = [],[]
    for r in range(max(0,c-l),min(c,k)+1):
        for i,(ins,outs) in enumerate(left):
            row = np.zeros(l,dtype=object)
            for j,(s,t) in enumerate(right):
                I,O = ins|s,outs|t
                if I&O: continue
                m = C(c-I.bit_count()-O.bit_count(),r-I.bit_count())
                if m: row += m*basis(v,l,sf,c-r,j)
            if np.any(row):
                A.append(basis(u,k,se,r,i))
                B.append(row)
    if not A: return np.zeros((k,l),dtype=object)
    return np.stack(A,axis=1) @ np.stack(B)

def certify(k,l,c):
    p0,q0 = max(2,c-2*k+1),max(2,c-2*l+1)
    N = coefficients(k,l,c,p0,q0)
    s,spare = divmod(2*(k+l)-2-c,2)
    h = (c-1)//2
    P,ts = [],[]
    for t in range(max(0,h-l+1),min(h,k-1)+1):
        i,j = k-1-t,l-1-h+t
        assert i+j==s
        X = np.array([L(p0+2*i,i-a) for a in range(k)],dtype=object)
        Y = np.array([L(q0+2*j,j-b) for b in range(l)],dtype=object)
        P.append((1<<spare)*np.outer(X,Y))
        ts.append(t)
    gap0 = int(N[0,0])-max(int(A[0,0]) for A in P)
    target = N.copy()
    target[0,0] += 1
    Delta = np.stack([(A-target).ravel() for A in P])
    def valid(w):
        return min(np.array(w,dtype=object) @ Delta) >= 0
    for name,w in (("binomial",[C(h,t) for t in ts]),("uniform",[1]*len(ts))):
        if valid(w): return name,gap0
    if len(ts)==1: return "unresolved",gap0
    if len(ts)==2:
        lo,hi = Fraction(0),Fraction(1)
        for a,b in zip(*Delta):
            if a>b: lo=max(lo,Fraction(-b,a-b))
            elif a<b: hi=min(hi,Fraction(b,b-a))
            elif a<0: return "unresolved",gap0
        if lo<=hi:
            w = [lo.numerator,lo.denominator-lo.numerator]
            assert valid(w)
            return "rational interval",gap0
        return "unresolved",gap0
    # Floating LP only proposes weights. A result counts solely when all
    # integer coefficient inequalities pass with explicit integer weights.
    F = np.asarray(Delta.T,dtype=float)
    scale = np.max(np.abs(F),axis=1)
    F = F[scale>0]/scale[scale>0,None]
    d = len(ts)
    opt = linprog([0]*d+[-1],A_ub=np.c_[-F,np.ones(len(F))],
                  b_ub=np.zeros(len(F)),A_eq=[[1]*d+[0]],b_eq=[1],
                  bounds=[(0,1)]*d+[(None,None)],method="highs")
    if opt.success:
        for den in (50,10000,1000000000):
            w = [Fraction(float(t)).limit_denominator(den) for t in opt.x[:d]]
            g = lcm(*(v.denominator for v in w))
            z = [int(g*v) for v in w]
            if sum(z)>0 and valid(z):
                return "integer-verified LP",gap0
    return "unresolved",gap0

# Cross-check the polynomial itself, not just its evaluations at the anchor.
for k,l,c in ((2,2,3),(4,5,7),(3,7,2),(5,5,1),(3,4,6)):
    p,q = max(2,c-2*k+1),max(2,c-2*l+1)
    A = coefficients(k,l,c,p,q)
    for i,j in ((1,0),(0,2),(4,3)):
        N = sum(C(i,a)*C(j,b)*A[a,b] for a in range(k) for b in range(l))
        assert N == coefficients(k,l,c,p+i,q+j)[0,0]

stats = Counter()
miss = []
worst = (-10**100,None)
for k in range(2,41):
    for l in range(k,41):
        for c in range(1,(k+l if l<=16 else 4)+1):
            name,gap = certify(k,l,c)
            stats[("c<=4" if c<=4 else "c>=5",name)] += 1
            if name=="unresolved": miss.append((k,l,c,gap))
            if gap>worst[0]: worst = gap,(k,l,c)
print("Infinite p,q quadrants; k,l<=40 at c<=4 and k,l<=16 at all compatible c:")
print(sorted(stats.items()))
print("Unresolved by coefficient domination:",len(miss),"first 30:",miss[:30])
print("Largest anchor gap to the best of the comparison splits:",worst)
```
