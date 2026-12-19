```python
from itertools import combinations,permutations,product
from collections import Counter
from fractions import Fraction as F
from math import comb,lcm
import numpy as np
from scipy.optimize import linprog

E,H,R=2047,47,7
def pts(m): return [j for j in range(11) if m>>j&1]
def sub(m,k): return [sum(1<<i for i in u) for u in combinations(pts(m),k)]
old=sorted({((h<<i)|(h>>(11-i)))&E for h in (47,115,155,213,233,331) for i in range(11)})
K=sorted(set(old)-{H}|set(sub(H,4)))
Ts=sub(E,3)
A,B,C=map(pts,(R,H^R,E^H))
grp=[]
for aa,bb,cc in product(permutations(A),permutations(B),permutations(C)):
    pi=dict(zip(A+B+C,aa+bb+cc))
    def im(m): return sum(1<<pi[j] for j in pts(m))
    if all(im(h) in old for h in old): grp.append([im(m) for m in range(2048)])
print("Correction: turn 2 cap for orbit 466 at a=12 was 5, not 4;",
      "correct invariant lower bound =",117-6*(comb(5,4)-comb(4,4)))
# a=7: at most one outside heavy, unchanged non-R pentads <=3.
# Through R, sum d <=2, d=b-3, with maximal loss 3.
print("unrestricted a=7 Q lower bound",comb(6,4)+4-7-3-(7-4))

# Pair charging. Choose an empty-interval witness m and point-interval
# witnesses n_i. Directed pair weights m_i n_ij total a^2 and give
# >=z(G)^2 to pairs in G for every positive-height flat G of rank >=3.
# Upper-bound loss at each pair by an EXACT local search, with the three
# through-R excesses fixed globally. Dropping nonpositive losses is safe.
a=8
through=sorted(h for h in old if h!=H and h&R==R)
def fixed(h,d):
    return (4 if h&R==R else 0) if h&H==h else 3+d[through.index(h)] if h in through else None
Tdeg={u:sum(u&h==u for h in K) for u in Ts}
scale=lcm(9,*(b*b for b in range(4,7)))
def pairbound(P,d):
    t=[u for u in Ts if u&P==P]
    hs=[h for h in K if h&P==P]
    normal=[h for h in hs if fixed(h,d) is None]
    frozen=[h for h in hs if fixed(h,d) is not None]
    sz=len(t)
    inc=np.array([[int(h&u==u) for h in hs] for u in t],np.int64)
    tc=np.array([0 if u&H==u and u!=R else 3 for u in t])
    base=np.array([3 if u==R else 0 for u in t])
    ix=[hs.index(h) for h in normal]
    # Every row selects which ordinary incident pentads have height 4;
    # nonselected ones can have heights 0..3. Set unspecified values to
    # their necessary minima, not to an asserted actual height.
    bits=((np.arange(1<<len(ix))[:,None]>>np.arange(len(ix)))&1).astype(np.int64)
    hh=np.zeros((len(bits),len(hs)),np.int64)
    hh[:,ix]=4*bits
    for h in frozen: hh[:,hs.index(h)]=fixed(h,d)
    loss=bits.sum(axis=1)*(scale//16)+sum(comb(v,4)*(scale//(v*v))
                        for h in frozen if (v:=fixed(h,d))>=4)
    caps=np.zeros_like(hh)+3
    caps[:,ix]+=bits
    for h in frozen: caps[:,hs.index(h)]=fixed(h,d)
    # Any two incident hyperplanes give a disjoint demand above their meet.
    low0=np.zeros((len(bits),sz),np.int64)+base
    viable=np.ones(len(bits),bool)
    for i,j in combinations(range(len(hs)),2):
        meet=hs[i]&hs[j]
        if meet==P: viable &= hh[:,i]+hh[:,j]<=a
        else:
            k=t.index(meet)
            low0[:,k]=np.maximum(low0[:,k],hh[:,i]+hh[:,j]-a)
    best=0
    free=[k for k,u in enumerate(t) if u!=R and tc[k]]
    den=inc.sum(axis=1)-1
    for n in range((a-int(base.sum()))//3+1):
        for selected in combinations(free,n):
            lo=low0.copy()
            if selected: lo[:,list(selected)]=3
            high=base.copy()
            if selected: high[list(selected)]=3
            # Enumerating ALL heavy triples through P, so others <=2.
            upper=np.where(high==3,3,np.minimum(tc,2))
            hslo=hh.copy()
            ok=viable.copy()
            for step in range(12):
                ok &= (lo<=upper).all(axis=1)&(lo.sum(axis=1)<=a)
                if not ok.any(): break
                hnext=np.maximum(hslo,lo@inc)
                ok &= (hnext<=caps).all(axis=1)
                sums=hnext@inc.T
                tnext=np.maximum(lo,(sums-a+den-1)//den)
                if np.array_equal(hslo,hnext) and np.array_equal(lo,tnext): break
                hslo,lo=hnext,tnext
            if not ok.any(): continue
            # Further cut: [P,E] gives disjoint demand for disjoint blocks.
            for i,j in combinations(range(len(hs)),2):
                if hs[i]&hs[j]==P: ok &= hnext[:,i]+hnext[:,j]<=a
            cost=loss.copy()
            for k in np.flatnonzero(high):
                cost+=np.maximum(0,a-1+3*den[k]-sums[:,k])*(scale//9)
            if ok.any(): best=max(best,int(cost[ok].max()))
    return F(best,scale)

# Optimize the point and empty witness charges using only fixed demands.
# A rounded dual with its residual repaired by the total-mass identity
# yields a rational upper bound, irrespective of numerical LP tolerances.
def uppercharge(P,obj,d):
    js=pts(E^P)
    data=[(R,3)]+[(h,fixed(h,d)) for h in K if fixed(h,d)]
    data=[(m,b) for m,b in data if m&P==P]
    mat=np.array([[int(m>>j&1) for j in js] for m,b in data],dtype=int)
    rhs=[b for m,b in data]
    c=[obj[j] for j in js]
    sol=linprog([-float(v) for v in c],A_ub=-mat,b_ub=-np.array(rhs),
                A_eq=np.ones((1,len(js))),b_eq=[a],bounds=(0,None),method="highs")
    assert sol.success
    y=[max(F(0),F(float(-v)).limit_denominator(100000)) for v in sol.ineqlin.marginals]
    top=max(c[i]+sum(y[k]*int(mat[k,i]) for k in range(len(y))) for i in range(len(c)))
    return a*top-sum(yv*b for yv,b in zip(y,rhs))
for d in combinations(range(6),3):
    pass
for d in product(range(4),repeat=3):
    if list(d)!=sorted(d) or sum(d)>3: continue
    g=[p for p in grp if all(d[through.index(p[h])]==d[i] for i,h in enumerate(through))]
    pairs=sub(E,2)
    cache={}
    for p in pairs:
        q=min(z[p] for z in g)
        if q not in cache: cache[q]=pairbound(q,d)
    vals={p:cache[min(z[p] for z in g)] for p in pairs}
    point={i:uppercharge(1<<i,{j:vals[(1<<i)|(1<<j)] for j in pts(E^(1<<i))},d) for i in pts(E)}
    absolute=uppercharge(0,point,d)
    print("a=8, d sorted, pair orbits, largest local price, certified Q lower bound",
          d,len(cache),max(cache.values()),comb(a-1,4)-int(absolute),flush=True)
```
