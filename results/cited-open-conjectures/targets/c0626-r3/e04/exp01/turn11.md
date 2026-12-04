```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
from math import comb, factorial, prod
import numpy as np

# Three active columns: compute the EXACT minimum of every cut over all
# tables with given row and column totals. No binning or sampling.
# For three columns, every proper nonempty column subset is a singleton
# or its complement, so each row group's possible column totals form a
# box intersected with a fixed-sum plane.
@lru_cache(None)
def comp(s,caps):
    if not caps:
        return ((),) if s==0 else ()
    return tuple((v,)+u for v in range(max(0,s-sum(caps[1:])),min(s,caps[0])+1)
                 for u in comp(s-v,caps[1:]))

def parts(n,h,l):
    return [v for v in comp(37,(h,)*n) if min(v)>=l and tuple(sorted(v,reverse=True))==v]
def mult(p):
    return factorial(len(p))//prod(factorial(n) for n in Counter(p).values())

rows,cols=parts(4,18,0),parts(3,24,1)
M=np.array([[(m>>i)&1 for i in range(4)] for m in range(16)],dtype=np.int16)
J=np.array([[(m>>j)&1 for j in range(3)] for m in range(8)],dtype=np.int16)
ni,nj=M.sum(1),J.sum(1)
base=2*ni[:,None]*nj

@lru_cache(None)
def rowdata(r):
    r=np.array(r)
    return M@r,M@np.maximum(0,r-12),M@np.minimum(6,r)

def exactcuts(r,c):
    total,l,u=rowdata(r)
    c=np.array(c)
    low=np.maximum(l[:,None],c-u[::-1,None])
    high=np.minimum(u[:,None],c-l[::-1,None])
    assert (low<=high).all() and (low.sum(1)<=total).all() and (high.sum(1)>=total).all()
    return base+np.maximum(low@J.T,total[:,None]-high@(1-J).T)

@lru_cache(None)
def rowways(r):
    # Coefficients count labelled rows; column 2 is forced by the sum.
    p=np.zeros((25,25),dtype=np.int64)
    p[0,0]=1
    for v in r:
        q=np.zeros_like(p)
        for a,b,_ in comp(v,(6,6,6)):
            q[a:,b:]+=p[:25-a,:25-b]
        p=q
    return p

@lru_cache(None)
def needs(r):
    opts=comp(5,tuple((12+a)//9 for a in r))
    return np.array(opts,dtype=np.int16)@M.T*9

@lru_cache(None)
def capacity(c):
    opts=comp(5,tuple((8+b)//9 for b in c))
    return (9*np.array(opts,dtype=np.int16)).reshape(-1,3)@(1-J).T

# Split stubborn exact total profiles ONE step further by the first
# sorted row's three individual entries. Recompute the exact minimum cut
# on the other three rows, then add the fixed row back.
H=M[:8,:3]
nh=H.sum(1)
@lru_cache(None)
def subrows(r):
    r=np.array(r)
    return H@r,H@np.maximum(0,r-12),H@np.minimum(6,r)

def refined(r,c,v):
    a,l,u=subrows(r[1:])
    c1=np.array(c)-v
    low=np.maximum(l[:,None],c1-u[::-1,None])
    high=np.minimum(u[:,None],c1-l[::-1,None])
    if (low>high).any() or (low.sum(1)>a).any() or (high.sum(1)<a).any():
        return None
    s=np.maximum(low@J.T,a[:,None]-high@(1-J).T)
    return base+s[np.arange(16)//2]+M[:,:1]*(v@J.T)

def hits(lb,r,c):
    cols=capacity(c)
    if not len(cols): return False
    lim=(lb[None,:,:]+cols[:,None,:]).min(2)
    return bool((needs(r)[None,:,:]<=lim[:,None,:]).all(2).any())

# Unlike the earlier "needs labels" examples, count exactly how much of
# this stratum is certified, including the sizes of refined subclasses.
@lru_cache(None)
def restways(r):
    return rowways(r)
counts,profiles=Counter(),Counter()
refinement=Counter()
hard=[]
for r in rows:
    p=rowways(r)
    for c in cols:
        coeff=int(p[c[0],c[1]])
        if not coeff: continue
        w=comb(6,3)*mult(r)*mult(c)
        lb=exactcuts(r,c)
        if hits(lb,r,c):
            counts["common for entire profile"]+=coeff*w
            profiles["common for entire profile"]+=1
            continue
        good=bad=0
        for vv in comp(r[0],(6,6,6)):
            v=np.array(vv)
            d=np.array(c)-v
            if (d<0).any() or max(d)>18: continue
            n=int(restways(r[1:])[d[0],d[1]])
            if not n: continue
            bound=refined(r,c,v)
            assert bound is not None and (bound>=lb).all()
            if hits(bound,r,c):
                good+=n
                refinement["good"]+=1
            else:
                bad+=n
                refinement["unresolved"]+=1
        assert good+bad==coeff
        counts["certified after fixing first row"]+=good*w
        counts["unresolved"]+=bad*w
        profiles["fully resolved after split" if not bad else "partially or wholly unresolved"]+=1
        if bad:
            hard.append((bad*w,r,c,bad,coeff))

# Independent scalar generating function for the total, requiring every
# distinguished column to have strictly positive surplus.
col=[len(comp(k,(6,)*4)) if k else 0 for k in range(25)]
expected=comb(6,3)*sum(col[a]*col[b]*col[37-a-b] for a,b in product(range(25),repeat=2)
                        if 0<=37-a-b<=24)
assert sum(counts.values())==expected and sum(profiles.values())==10279
print("three-active-column labelled tables",expected,"exact classifications",dict(counts))
print("sorted total profiles",dict(profiles),"first-row subclasses",dict(refinement))
print("largest still unresolved profile classes (labelled count, row totals surplus,"
      " column totals surplus, unresolved / all with fixed sorted totals):",sorted(hard,reverse=True)[:5])
```
