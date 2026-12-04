```python
from itertools import combinations
from fractions import Fraction as R
from math import ceil
import numpy as np
from scipy.optimize import linprog
import sympy as sp

pts = tuple(range(1,16))
lines = sorted({tuple(sorted((p,q,p^q))) for p,q in combinations(pts,2)})
planes = [tuple(p for p in pts if (p&t).bit_count()%2==0) for t in pts]
types = [list(map(frozenset,x)) for x in ([()],[(p,) for p in pts],lines,planes)]
rows = [
(19622,12,{8:6,15:4},{},0,{2:4,3:4,4:6,6:4,7:6,12:6},{8:6,15:4},{8:5},0),
(1013,8,{14:4,21:3},{},0,{0:3,6:4,7:4,9:3,10:3,14:4},{14:4,21:3},{0:3},0),
(1944,12,{6:6,16:5},{},1,{3:5,5:6,9:6,10:5,11:6,14:5},{6:6,9:1,16:5},{i:3 if i==10 else 1 for i in range(15)},2),
(829,10,{2:2,16:5},{},0,{3:5,5:2,7:2,10:5,13:2,14:5},{2:2,16:5,26:1},{7:5},0),
(18356,9,{19:5,33:3},{},0,{0:5,1:5,2:5,4:3,8:1,10:3,13:3},{19:5,33:3},{4:3},0),
(8989,9,{5:4},{2:1},0,{1:4,11:4,13:4},{0:1,5:4,13:1,14:1,15:1,16:1,17:1,18:1},{2:5},0)]
def flats(row,n):
    _,a,c,d,z,b,f,e,g = row
    weights = [(c,d,{0:z}),(b,f,e,{0:g})]
    new = range(16,16+n)
    ans = []
    for r,ww in zip((2,3),weights):
        ans.append({F|frozenset(S):ww[j].get(i,0)
                    for j in range(r+1) for i,F in enumerate(types[r-j])
                    for S in combinations(new,j)})
    return ans
def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6
def vq(a,lc,hb):
    V = a**3-sum(b**3 for b in hb.values())
    Q = C3(a-1)-sum(C3(b) for b in hb.values())
    for L,c in lc.items():
        if not c: continue
        bs = [b for H,b in hb.items() if L<H]
        k,B = len(bs),sum(bs)
        V += 3*(B-a)*c*c-2*(k-1)*c**3
        Q += (1+B-a)*C2(c)-(k-1)*(c**3-c)//3
    return V,Q
def cover(atoms,demands):
    # min sum x for x>=0 with subset-sum lower bounds; exhibit and
    # check both rational primal and dual witnesses at the optimum.
    demands = [(F,h) for F,h in demands if h>0]
    if not demands: return R(0),[]
    mat = [[int(S<=F) for S in atoms] for F,_ in demands]
    h = [v for _,v in demands]
    res = linprog(np.ones(len(atoms)),A_ub=-np.array(mat),b_ub=-np.array(h),bounds=(0,None),method="highs")
    assert res.success
    rat = lambda xs:[R(float(t)).limit_denominator(100000) for t in xs]
    x,y = rat(res.x),rat(-res.ineqlin.marginals)
    assert min(x+y)>=0 and all(sum(x[i] for i,t in enumerate(m) if t)>=v for m,v in zip(mat,h))
    assert all(sum(y[i] for i,m in enumerate(mat) if m[j])<=1 for j in range(len(x)))
    val = sum(v*t for v,t in zip(h,y))
    assert val==sum(x)
    return val,[(tuple(sorted(F)),str(t)) for (F,_),t in zip(demands,y) if t]

# Every flag breaks into successive intervals. The only nonsingleton
# covering LPs are the empty flag, {p}, and {H}. The {p,H} interval
# is the pencil sum; above {L} there is one partition into H\L.
def nef_threshold(lc,hb,n):
    atoms = [frozenset([p]) for p in range(1,16+n)]
    empty,dual = cover(atoms,list(lc.items())+list(hb.items()))
    bounds = {"empty":empty}
    for p in atoms:
        star = [L for L in lc if p<=L]
        base = sum(lc[L] for L in star)
        ds = [(H,b-sum(lc[L] for L in star if L<H)) for H,b in hb.items() if p<=H]
        assert min(t for _,t in ds)>=0, ("p,H fails",p)
        extra,_ = cover(star,ds)
        bounds["p"+str(next(iter(p)))] = base+extra
    for H,b in hb.items():
        val,_ = cover([p for p in atoms if p<=H],[(L,c) for L,c in lc.items() if L<H])
        assert val<=b, ("H fails at every a",H,b,val)
    bounds["line"] = max(sum(b-c for H,b in hb.items() if L<H)+c for L,c in lc.items())
    mx = max(bounds.values())
    return empty,dual,mx,[k for k,v in bounds.items() if v==mx]

n = sp.Symbol("n",real=True)
for row in rows:
    trial,a,*_ = row
    lc,hb = flats(row,3)
    empty,dual,mx,active = nef_threshold(lc,hb,3)
    v,q = vq(a,lc,hb)
    vals = [vq(a,*flats(row,i)) for i in range(5)]
    polys = [sp.interpolate([(i,vs[j]) for i,vs in enumerate(vals[:4])],n).expand() for j in (0,1)]
    assert [p.subs(n,4) for p in polys]==list(vals[4])
    domain = sp.reduce_inequalities([n>=3,polys[0]>0,polys[1]<0],n).as_set()
    print("trial",trial,"a,V,Q",(a,v,q),"all integer sign-passing n:",sp.Intersection(domain,sp.S.Integers))
    print("empty minimum",str(empty),"dual (flat,weight)",dual)
    print("exact nef threshold at n=3",str(mx),"active",active,"V,Q at first integral nef a",vq(ceil(mx),lc,hb))
```
