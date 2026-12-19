```python
from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

E,H,R=2047,47,7
def pts(m): return [i for i in range(11) if m>>i&1]
def mask(I): return sum(1<<i for i in I)
def sub(m,k): return [mask(I) for I in combinations(pts(m),k)]
old=sorted({((h<<i)|(h>>(11-i)))&E for h in (47,115,155,213,233,331) for i in range(11)})
new=sorted(set(old)-{H}|set(sub(H,4)))
T=sub(E,3)
A,B,C=map(pts,(R,H^R,E^H))
def image(m,p): return mask(p[i] for i in pts(m))
group=[]
for a,b,c in product(permutations(A),permutations(B),permutations(C)):
    p=dict(zip(A+B+C,a+b+c))
    if all(image(h,p) in old for h in old): group.append(p)
def orbits(fam):
    left=set(fam); ans=[]
    while left:
        m=min(left); o=sorted({image(m,p) for p in group}); ans.append(o); left.difference_update(o)
    return ans
O=orbits(set(old)-{H})+orbits(set(T)-set(sub(H,3)))
N=len(O)
idx={m:i for i,o in enumerate(O) for m in o}
flats=[0]+sub(E,1)+sub(E,2)+T+new+[E]
imgs={m:tuple(image(m,p) for p in group) for m in flats}
def model(a):
    nv=N; rows=[]; rhs=[]
    def add(d,b):
        rows.append({j:c for j,c in d.items() if c}); rhs.append(b)
    def z(m):
        return (idx[m],0) if m in idx else (None,a if m==E else 3 if m==R else 4 if m in new and m&H==m and m&R==R else 0)
    for i,o in enumerate(O): add({i:1},3 if o[0] in T else a)
    for P in flats:
        if min(imgs[P])!=P: continue
        stab=[i for i,v in enumerate(imgs[P]) if v==P]
        for F in flats:
            if P==F or P&F!=P or min(imgs[F][i] for i in stab)!=F: continue
            mid=[G for G in flats if G!=P and G!=F and P&G==P and G&F==G]
            if not mid: continue
            g=[i for i in stab if imgs[F][i]==F]
            po={}
            for j in pts(F^P):
                if j not in po:
                    for i in g: po[group[i][j]]=nv
                    nv+=1
            jP,cP=z(P)
            for G in [F]+mid:
                if G!=F and G!=min(imgs[G][i] for i in g): continue
                jG,cG=z(G)
                d=Counter()
                if jG is not None: d[jG]+=1
                if jP is not None: d[jP]-=1
                for j in pts(G^P): d[po[j]]-=1
                add(d,cP-cG)
                if G==F: add({j:-v for j,v in d.items()},cG-cP)
    ii,jj,vv=zip(*[(i,j,v) for i,d in enumerate(rows) for j,v in d.items()])
    M=coo_matrix((vv,(ii,jj)),shape=(len(rows),nv)).tocsr()
    return M,np.array(rhs,dtype=np.int64)
# All heights are monotone in this slice for a nef row: [pair,pentad]
# bounds every contained triple, and the search caps every pentad by a.
# For an interval, singleton masses can be taken nonnegative: redistribute
# each lower-cover block total evenly inside that block. Hence all variables
# (including the witness masses) have the rigorous box bound [0,a].
for a in range(5,13):
    M,b=model(a); upper=[]
    for i in range(N):
        c=np.zeros(M.shape[1],dtype=np.int64); c[i]=1
        sol=linprog(-c,A_ub=M,b_ub=b,bounds=(0,None),method="highs")
        assert sol.success
        scale=100000
        y=np.maximum(0,np.rint(-sol.ineqlin.marginals*scale)).astype(np.int64)
        residual=c*scale-M.T@y
        cert=int(b@y)+a*int(np.maximum(0,residual).sum())
        u=cert//scale
        assert u>=int(np.floor(-sol.fun+1e-8))
        upper.append(u)
    hcap=upper[:11]; tcap=upper[11:]
    print("a",a,"certified pentad caps",hcap,"possible height-3 outside orbits",
          [(o[0],len(o)) for o,k in zip(O[11:],tcap) if k>=3],flush=True)
    if a==5: print("orbit representatives",[o[0] for o in O],"LP dimensions",M.shape)
# Also an asymmetric bound, not using orbit caps.  Each outside triple and
# each pentad not through R meets either fixed height-four hyperplane in a
# zero-height flat. The two demands after that meet are disjoint.
# Thus both heights are <=a-4. On [R,E], sum(d_i)<=a-5, where 3+d_i
# are the three old pentads through R. For a<=6 only these can vary Q.
for a in [5,6]:
    vals=Counter()
    for d in product(range(a-4),repeat=3):
        if sum(d)<=a-5:
            q=comb(a-1,4)+4-a+sum(t-comb(3+t,4) for t in d)
            vals[q]+=1
    print("asymmetric necessary-bound Q distribution on through-R tuples",a,sorted(vals.items()))
```
