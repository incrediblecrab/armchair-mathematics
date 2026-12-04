```python
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from time import monotonic
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# The only ratio not yet excluded by seven disjoint pairs alone is r=1.
# Try a square/star marginal LP with complete cap-three star distributions.
# A positive integer-checked dual bound excludes arbitrary labelings:
# the permutation symmetry is applied to a distribution, not to a labeling.
deadline = monotonic() + 260

def test(h,p,t,R):
    ks = (1,)*h + (2,)*p + (3,)*t
    n = sum(ks)
    groups = []
    owner = []
    for a,k in enumerate(ks):
        groups.append(tuple(range(len(owner),len(owner)+k)))
        owner.extend([a]*k)
    masks = tuple(sum(1<<i for i in G) for G in groups)
    runs = [tuple(i for i,k in enumerate(ks) if k==s)
            for s in sorted(set(ks))]
    weights = [tuple(v for u in us for v in u) for us in product(*(
        combinations_with_replacement(range(ks[G[0]]+1),len(G)) for G in runs))]
    weights = [w for w in weights if sum(w)<=R]
    rep = {w:sum(1<<i for G,j in zip(groups,w) for i in G[:j])
           for w in weights}
    @lru_cache(None)
    def local(x):
        js = tuple((x&m).bit_count() for m in masks)
        w = tuple(j for G in runs for j in sorted(js[a] for a in G))
        ds = tuple((ks[a],js[a],(x>>i)&1) for i,a in enumerate(owner))
        return w,ds

    def shape(ds,dirs):
        if not dirs: return ()
        if len(dirs)==1: return (ds[dirs[0]],)
        i,j = dirs
        return (*sorted((ds[i],ds[j])),owner[i]==owner[j])

    costs = []
    rr,cc,vv,bb = [],[],[],[]
    def var(c=0):
        costs.append(c)
        return len(costs)-1
    def eq(terms,b=0):
        row=len(bb); bb.append(b)
        for col,val in terms:
            if val:
                rr.append(row); cc.append(col); vv.append(val)
    feats={}
    def feature(w,b,key):
        tag=(w,b,key)
        if tag not in feats: feats[tag]=var()
        return feats[tag]

    for w in weights:
        x=rep[w]
        _,ds=local(x)
        avail=[i for i in range(n) if sum(w)<R or (x>>i)&1]
        shapes={}
        for d in range(3):
            for D in combinations(avail,d):
                shapes.setdefault(shape(ds,D),sum(1<<i for i in D))
        # Equal radius-R star masks under the stabilizer of the center
        # have a common probability PER MASK. Thus all coefficients below
        # are integer counts, with no division by an orbit size.
        classes=defaultdict(list)
        for d in range(4):
            for D in combinations(avail,d):
                z=sum(1<<i for i in D)
                sig=tuple(sorted((k,j,(z&m&x).bit_count(),(z&m&~x).bit_count())
                                 for k,j,m in zip(ks,w,masks)))
                classes[sig].append(z)
        nz=[(k,j) for k,j in zip(ks,w) if j]
        zero=(not nz or nz==[(2,1)])
        one=(len(nz)==1 and nz[0] in ((1,1),(2,2),(3,2)))
        assert not (zero and one)
        norm=[]
        for b in (0,1):
            rows={key:[(feature(w,b,key),-1)] for key in shapes}
            if not (b and zero):
                for zs in classes.values():
                    c=var(len(zs) if one and not b else 0)
                    norm.append((c,len(zs)))
                    for key,M in shapes.items():
                        k=sum((z&M)==M for z in zs)
                        if k: rows[key].append((c,k))
            for row in rows.values(): eq(row)
        eq(norm,1)

    faces=0
    for w in weights:
        if sum(w)+2>R: continue
        x=rep[w]; ds=local(x)[1]
        seen=set()
        for i,j in combinations([u for u in range(n) if not (x>>u)&1],2):
            key=shape(ds,(i,j))
            if key in seen: continue
            seen.add(key); faces+=1
            q=[var() for _ in range(16)]
            eq([(c,1) for c in q],1)
            for a,y in enumerate((x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j))):
                v,ds1=local(y)
                for b in (0,1):
                    for D in ((),(i,),(j,),(i,j)):
                        if not D and not b: continue  # follows by normalization
                        f=feature(v,b,shape(ds1,D))
                        row=[(f,-1)]
                        for z,c in enumerate(q):
                            lab=lambda a: (z>>a)&1
                            if lab(a)==b and all(lab(a^(1 if u==i else 2))!=b for u in D):
                                row.append((c,1))
                        eq(row)
    A=coo_matrix((np.array(vv,dtype=np.int64),(rr,cc)),
                 shape=(len(bb),len(costs))).tocsr()
    b=np.array(bb,dtype=np.int64); c=np.array(costs,dtype=np.int64)
    remaining=deadline-monotonic()
    if remaining<1: return "budget"
    sol=linprog(c,A_eq=A,b_eq=b,bounds=(0,1),method="highs",
                options={"time_limit":min(22.,remaining)})
    if not sol.success: return ("solver limit",sol.status)
    if sol.fun<1e-8: return ("no separation",len(weights),faces)
    # For every real x in the unit box with Ax=b,
    # scale*c.x >= y.b + sum_j min(0,scale*c_j-(A^T*y)_j).
    for scale in (10**4,10**6,10**8):
        y=np.rint(scale*sol.eqlin.marginals).astype(np.int64)
        assert int(abs(y).max())*int(abs(A).sum(axis=0).max()) + scale*int(c.max()) < 2**62
        reduced=scale*c-A.T@y
        lb=sum(int(yi)*int(bi) for yi,bi in zip(y,b))+sum(int(z) for z in reduced if z<0)
        if lb>0:
            return ("CERT",str(Fraction(lb,scale)),int(np.count_nonzero(y)),
                    A.shape,len(weights),faces)
    return ("no integer certificate",sol.fun)

# Whenever a matching pair has an accepting singleton, fix its partner
# to zero. Repeat until all residual matching singletons reject; h<=3.
# Start with seven arbitrary disjoint pairs. If not enough, preserve a
# triangle, then successively preserve more of the forced triangles.
# The common subprofile with t retained triangles has 7-t other blocks:
# discard other blocks, select one edge in each unretained triangle, and
# pad forced singleton blocks by ignored bits before normalization.
certified=set()
for total,t in [(7,0),(7,1),(7,3),(7,5),(8,1),(8,3),(9,1)]:
    rows=total-t
    todo=set(range(min(3,rows)+1))
    for R in (4,5,6,8,10,19):
        for h in sorted(todo):
            if monotonic()>deadline: break
            p=rows-h
            if any(H<=h and P<=p and T<=t for H,P,T in certified):
                todo.remove(h); continue
            radius=min(R,h+2*p+3*t)
            ts=monotonic()
            result=test(h,p,t,radius)
            print("h,p,t",h,p,t,"radius",radius,result,
                  "seconds",round(monotonic()-ts,2),flush=True)
            if result[0]=="CERT":
                certified.add((h,p,t)); todo.remove(h)
        if not todo or monotonic()>deadline: break
    if not todo and total==7 and t==0:
        print("Seven disjoint pairs alone suffice at the unit ratio.",flush=True)
        break
    if monotonic()>deadline: break
print("Integer-certified normalized unit-ratio subprofiles:",sorted(certified),flush=True)
```
