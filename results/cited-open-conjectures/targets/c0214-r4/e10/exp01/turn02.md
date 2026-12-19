```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np

def masks_with_runs(L, k):
    for r in range(k, (L + 1)//2 + 1):
        for ends in combinations(range(L + 1), 2*r):
            yield sum((1 << b) - (1 << a) for a, b in zip(ends[::2], ends[1::2]))

def parts(mask):
    return tuple(i for i in range(mask.bit_length(), 0, -1) if mask >> (i-1) & 1)

def geometry(lam, mu):
    if len(mu) > len(lam):
        return None
    m = mu + (0,)*(len(lam)-len(mu))
    if any(a > b for a, b in zip(m, lam)) or m[0] == lam[0]:
        return None
    R = [(i, i+a, i+b-1) for i, (a,b) in enumerate(zip(m,lam)) if a < b]
    if any(j != i+1 or max(l,u) > min(r,v)
           for (i,l,r),(j,u,v) in zip(R,R[1:])):
        return None
    tip = (0,lam[0]-1)
    lo = sum((i,l) != tip and (s == 0 or not R[s-1][1] <= l <= R[s-1][2])
             for s,(i,l,r) in enumerate(R))
    hi = sum((i,r) != tip and (s+1 == len(R) or not R[s+1][1] <= r <= R[s+1][2])
             for s,(i,l,r) in enumerate(R))
    return lo, hi, sum(i == l for i,l,r in R)

def stratum(w,k):
    L = w-1
    masks = list(masks_with_runs(L,k))
    inners = [parts(((1<<L)-1)^b) for b in masks]
    groups = {}
    for b in masks:
        lam = (w,)+parts(b)
        group = {}
        for mu in inners:
            g = geometry(lam,mu)
            if g is not None and min(g[:2]) >= k:
                group[mu] = g
        if group:
            groups[lam] = group
    return groups

# An independent batched evaluation of the same marked-tip density.
# A,D = interval zetas without/with the tip. Closing an absent ideal
# by the tip replaces only row 1, hence the crossing block is T D.
# The fixed-tip filling polynomial at (t,u)=(0,j) is A^j T D^(-j).
# Forward differences in j are the coefficients in powers of (x-1).
def ideal_table(low, high):
    ideals = []
    def visit(i,p,t):
        if i == len(high):
            ideals.append(t)
            return
        for a in range(low[i],min(high[i],max(0,p-1))+1):
            visit(i+1,a,t+(a,))
    visit(0,high[0]+1,())
    loc = {v:i for i,v in enumerate(ideals)}
    edges = {}
    for z,v in enumerate(ideals):
        for i,a in enumerate(v):
            if a < high[i] and (i == 0 or a+1 < v[i-1]):
                u = v[:i]+(a+1,)+v[i+1:]
                edges.setdefault((i,a),([],[]))
                s,d = edges[i,a]
                s.append(z)
                d.append(loc[u])
    return ideals,loc,[(np.array(s,dtype=np.intp),np.array(d,dtype=np.intp))
                       for _,(s,d) in sorted(edges.items())]

def batch(lam,mus,deadline):
    w = lam[0]
    M = [m+(0,)*(len(lam)-len(m)) for m in mus]
    low = tuple(map(min,zip(*M)))
    sizes = [sum(lam)-sum(m) for m in M]
    n = max(sizes)
    I,idx,E = ideal_table(low,(w-1,)+lam[1:])
    J,jdx,F = ideal_table((w,)+low[1:],lam)
    T = np.array([jdx[(w,)+v[1:]] for v in I],dtype=np.intp)
    D = np.zeros(len(J),dtype=object)
    D[jdx[lam]] = 1
    pos = np.array([idx[m] for m in M],dtype=np.intp)
    use_rows = len(M) <= max(1,n//3)
    if use_rows:
        U = np.zeros((len(I),len(M)),dtype=object)
        U[pos,np.arange(len(M))] = 1
    vals = [[] for _ in M]
    for j in range(n):
        if monotonic() > deadline:
            raise TimeoutError
        v = D[T]
        if use_rows:
            res = v @ U
        else:
            for _ in range(j):
                for l,h in reversed(E):
                    v[l] += v[h]
            res = v[pos]
        for out,z,N in zip(vals,res,sizes):
            if j < N:
                out.append(int(z))
        if j+1 < n:
            for l,h in F:
                D[l] -= D[h]
            if use_rows:
                for l,h in E:
                    U[h] += U[l]
    result = {}
    for m,N,v in zip(mus,sizes,vals):
        d = []
        while v:
            d.append(v[0])
            v = [b-a for a,b in zip(v,v[1:])]
        # H = sum_j (-1)^j d_j (1-x)^j. Homogenize to degree N-1.
        B = [sum((-1)**j*d[j]*comb(N-1-j,i) for j in range(N-i))
             for i in range(N)]
        result[m] = B
    return result

def at(B,a,q):
    N = len(B)-1
    return Fraction(sum(b*a**i*(q-a)**(N-i) for i,b in enumerate(B)),q**N)

end = monotonic()+245
for lam,mu,formula in [
    ((4,3,1),(2,),lambda x:2*x**2*(1-x)**2),
    ((5,4,2,1),(2,),lambda x:2*x**3*(1-x)**3*(1+x+2*x*(1-x))),
]:
    B = batch(lam,[mu],end)[mu]
    assert all(at(B,a,len(B)) == formula(Fraction(a,len(B))) for a in range(len(B)+1))
    print("independent fixed-tip check",lam,mu,B,flush=True)

jobs = [(13,6),(15,7),(17,8),(19,9),(14,6),(13,5)]
for w,k in jobs:
    groups = stratum(w,k)
    print("census",w,k,"outers",len(groups),"connected cores",sum(map(len,groups.values())),
          "diagonal histogram",sorted(Counter(g[2] for G in groups.values() for g in G.values()).items()),
          flush=True)
    if monotonic() >= end:
        continue
    deadline = min(end,monotonic()+{13:75,14:45,15:28,17:35,19:40}[w])
    checked = 0
    nonnegative = 0
    minimum = None
    maxdiag = None
    for lam,G in groups.items():
        try:
            Bs = batch(lam,list(G),deadline)
        except TimeoutError:
            break
        for mu,B in Bs.items():
            checked += 1
            if min(B) < 0 or max(B) <= 0:
                print("inspect",lam,mu,B,flush=True)
            else:
                nonnegative += 1
            mid = at(B,1,2)
            if minimum is None or mid < minimum[0]:
                minimum = (mid,lam,mu)
            if maxdiag is None or (G[mu][2],len(B)) > maxdiag[:2]:
                i = next((i for i,b in enumerate(B) if b),len(B))
                e = max((i for i,b in enumerate(B) if b),default=-1)
                slope = sum((Fraction(b,len(B)*comb(len(B)-1,s)) for s,b in enumerate(B)),Fraction())
                maxdiag = (G[mu][2],len(B),lam,mu,G[mu],i,B[i:e+1],str(slope))
    print("result (width, corner threshold, completed, positive on (0,1))",
          w,k,checked,nonnegative,"minimum midpoint",minimum,"most diagonal cells",maxdiag,flush=True)
```


