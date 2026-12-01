```python
# Group the flag profiles from turn 5 by ordered bases. Each flag with
# jump sizes b occurs for exactly prod(b) ordered bases. For one basis,
# a nonbasis point enters when the last vertex of its fundamental support
# is encountered. Work backwards through a uniformly permuted basis:
# when k vertices and m unassigned supports remain, the number J assigned
# at this step satisfies E[J] >= 2m/k (simplicity). At the first step
# J>=1 too: the seeds and their nonprincipal extensions have no coloops.
# Test whether these constraints suffice to certify *all* extension paths.
import math
from functools import lru_cache
from collections import defaultdict
from fractions import Fraction
import numpy as np

@lru_cache(None)
def transform(r):
    W = defaultdict(lambda: [0]*5)
    for S in range(1<<(r-2)):
        if S & (S<<1):
            continue
        T = S
        while True:
            W[T][S.bit_count()] += (-1)**(S.bit_count()-T.bit_count())
            if not T:
                break
            T = (T-1)&S
    out = []
    for T,v in W.items():
        cuts = [0]+[j+1 for j in range(r-2) if T>>j&1]+[r]
        out.append((tuple(zip(cuts,cuts[1:])),tuple(v)))
    return out

@lru_cache(None)
def run(b):
    if not b:
        return 1
    return run(b[:-1])*math.comb(sum(b)-1,b[-1]-1)*math.factorial(b[-1])

@lru_cache(None)
def profile(b):
    r = len(b)
    prefix = [0]
    for v in b:
        prefix.append(prefix[-1]+v)
    H = {(i,j):run(b[i:j])*math.comb(prefix[j],prefix[i])
         for i in range(r) for j in range(i+1,r+1)}
    g = [0]*5
    for blocks,v in transform(r):
        c = math.prod(H[z] for z in blocks)
        for i,w in enumerate(v):
            g[i] += c*w
    return tuple(g)

@lru_cache(None)
def extremes(k,m,isroot):
    # Extreme points for a probability vector on the allowed integers
    # satisfying the lower bound on its mean. a,b are integer weights.
    js = range(int(isroot),m+1) if m else (0,)
    out = []
    for j in js:
        if j*k >= 2*m:
            out.append((j,1,j,0))
        else:
            for h in js:
                if h*k > 2*m:
                    out.append((j,h*k-2*m,h,2*m-j*k))
    assert out
    return out

def lower(r,m0,leaffn,exact=False):
    def rec(k,m,suffix):
        if k==2:
            return leaffn((1,1+m)+suffix)
        if m==0:
            return leaffn((1,)*k+suffix)
        ext = extremes(k,m,k==r)
        vals = {j:rec(k-1,m-j,(1+j,)+suffix)
                for j in sorted({p[i] for p in ext for i in (0,2)})}
        if exact:
            # Flooring can only weaken the lower bound.
            return min((a*vals[j]+b*vals[h])//(a+b) for j,a,h,b in ext)
        return np.minimum.reduce([
            vals[j] if b==0 else (a*vals[j]+b*vals[h])/(a+b)
            for j,a,h,b in ext])
    return rec(r,m0,())

def intervals(mask,ts):
    inds = np.flatnonzero(mask)
    if not len(inds):
        return []
    groups = np.split(inds,np.flatnonzero(np.diff(inds)>1)+1)
    return [(float(ts[g[0]]),float(ts[g[-1]])) for g in groups]

def simple_cut(lo,hi):
    if lo==hi:
        return Fraction(str(lo)).limit_denominator(1000000)
    for d in range(1,100001):
        a = math.floor(lo*d)+1
        if a < hi*d:
            return Fraction(a,d)
    return Fraction(str((lo+hi)/2))

for r in (9,10):
    ts = -np.geomspace(200,0.00002,280)
    T = np.vstack([ts**j/(1+abs(ts))**4 for j in range(5)])
    T = np.column_stack((T,-T))
    allpos = np.ones(len(ts),bool)
    allneg = allpos.copy()
    rows = []
    for m in range(3,8):
        def leaf(b):
            g = np.array(profile(b),dtype=float)
            return (g @ T)/(math.prod(b)*math.factorial(r+m))
        v = lower(r,m,leaf)
        pos,neg = (q>1.e-14 for q in np.split(v,2))
        allpos &= pos
        allneg &= neg
        print("rank",r,"depth",m-3,"positive certified grid regions (screen)",
              intervals(pos,ts),"negative",intervals(neg,ts),flush=True)
        rows.append((m,pos,neg))

    def trycert(m,pos,neg):
        # Zero is positive termwise, as is the quartic leading coefficient.
        # Only need three signed finite cuts: negative, positive, negative.
        choice = None
        for a,b in intervals(neg,ts):
            for c,d in intervals(pos,ts):
                for e,f in intervals(neg,ts):
                    if b<c and d<e:
                        choice = [simple_cut(a,b),simple_cut(c,d),simple_cut(e,f)]
                        break
                if choice: break
            if choice: break
        if choice is None:
            return False
        lbs = []
        for q,sign in zip(choice,(-1,1,-1)):
            a,b = q.numerator,q.denominator
            weights = [sign*a**j*b**(4-j) for j in range(5)]
            def exactleaf(z):
                return (2**32*sum(c*w for c,w in zip(profile(z),weights)))//math.prod(z)
            lbs.append(lower(r,m,exactleaf,True))
        print("EXACT ORDERED-BASIS BOUNDS rank/depth",r,m-3,
              "cuts",list(map(str,choice)),"scaled lower bounds",lbs,
              "all paths certified",min(lbs)>0,flush=True)
        return min(lbs)>0
    print("rank",r,"common grid regions",intervals(allpos,ts),
          intervals(allneg,ts),flush=True)
    for m,pos,neg in rows:
        if not trycert(m,allpos,allneg):
            trycert(m,pos,neg)
```
