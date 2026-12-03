```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from math import comb
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import numpy as np

# Exact necessary marginal test. Glue the height histograms on each
# line-plane incidence. Each line profile enforces its complete [L,E]
# budget. Each plane profile enforces every star and disjoint-edge bound.
# Forgetting labels only enlarges the feasible set. A floating LP proposes
# multipliers; pricing every column over Q certifies the reported bound.
def pts(g): return [1<<i for i in range(8) if g>>i&1]
def masks(k): return [sum(c) for c in combinations(pts(255),k)]
legs=[17<<i for i in range(4)]
X=85
Q=[i|j for i,j in combinations(legs,2) if i|j!=X]
L=masks(2)
H=sorted(Q+[h for h in masks(3) if not any(h&q==h for q in Q)])
def C(n,k):return comb(n,k)
types=Counter(tuple(sum(h.bit_count()==k and l&h==l for h in H) for k in (3,4)) for l in L)
print("line types (#triples,#quads) -> multiplicity",dict(types),flush=True)

@lru_cache(None)
def profiles(c,B,n):
    # For 4 points the only incidence types needed here are multisets
    # admitting at least one valid labeling.
    es=list(combinations(range(n),2))
    ans=set()
    def assign(bs,star):
        if len(bs)==len(es):
            ans.add(tuple(sorted(bs)));return
        i,j=es[len(bs)]
        for b in range(min(B,c-star[i],c-star[j])+1):
            if any(not ({i,j}&set(k)) and b+x>c for k,x in zip(es,bs)):continue
            star[i]+=b;star[j]+=b
            assign(bs+(b,),star)
            star[i]-=b;star[j]-=b
    assign((),[0]*n)
    return tuple(ans)

def run(t,B):
    blocks=[];cols=[]; costs=[]; constraints={}
    def row(key):
        if key not in constraints:constraints[key]=len(constraints)
        return constraints[key]
    # Minimize P-165. Inequalities are expressed as >=.
    bounds={('V',):1-1728,('tall',):1,('B',):1,('matching',):-12,
            ('star',):-8*12,('X',):1}
    for key in bounds:row(key)
    def col(block,p,v,stats):
        stats[('V',)]=v
        cols.append({row(k):int(x) for k,x in stats.items() if x})
        costs.append(p)
    for (n3,n4),cnt in sorted(types.items()):
        start=len(cols);m=n3+n4-1
        for b in range(B+1):
            top=min(12-b,t-b)
            aa=[(z,sum(z)) for z in combinations_with_replacement(range(top+1),n3) if sum(z)<=12-b]
            bb=[(z,sum(z)) for z in combinations_with_replacement(range(top+1),n4) if sum(z)<=12-b]
            for a,sa in aa:
                for q,sq in bb:
                    d=12-b-sa-sq
                    if d<0:continue
                    st=Counter((k,b,b+e) for k,es in [(3,a),(4,q)] for e in es)
                    st[('B',)]=int(b==B);st[('star',)]=-2*b
                    if 2*b>t:st[('matching',)]=-b
                    if b:st[('X',)]=1 # relaxation: any line, not just X
                    col(None,(1-d)*C(b,2)+m*C(b,3),m*b**3-3*d*b*b,st)
        blocks.append((start,len(cols),cnt))
    for k,cnt in [(3,36),(4,5)]:
        start=len(cols)
        for c in range(t+1):
            for bs in profiles(c,B,k):
                st={ (k,b,c):-n for b,n in Counter(bs).items()}
                if c==t:st[('tall',)]=1
                if k==3 and c:st[('X',)]=1
                col(None,-C(c,3),-c**3,st)
        blocks.append((start,len(cols),cnt))
    r=[];j=[];v=[]
    off=len(constraints)
    for k,(lo,hi,n) in enumerate(blocks):
        for i in range(lo,hi):
            for a,x in cols[i].items():
                r.append(a);j.append(i);v.append(x)
            r.append(off+k);j.append(i);v.append(1)
    mat=coo_matrix((v,(r,j)),shape=(off+len(blocks),len(cols))).tocsr()
    ng=len(bounds)
    eqrhs=np.r_[np.zeros(off-ng),[n for _,_,n in blocks]]
    lp=linprog(costs,A_ub=-mat[:ng],b_ub=[-z for z in bounds.values()],
               A_eq=mat[ng:],b_eq=eqrhs,bounds=(0,None),method="highs")
    if not lp.success:
        print("t,B",t,B,"no dual priced:",lp.message,flush=True);return
    # Use free consistency multipliers and nonnegative >= multipliers.
    # Convert to common-denominator integers for exact fast pricing.
    den=10**7
    y=[max(0,round(-x*den)) for x in lp.ineqlin.marginals]
    y.extend(round(x*den) for x in lp.eqlin.marginals[:off-ng])
    bound=165*den+sum(y[i]*z for i,z in enumerate(bounds.values()))
    for lo,hi,n in blocks:
        bound+=n*min(den*costs[i]-sum(y[j]*x for j,x in cols[i].items())
                     for i in range(lo,hi))
    exact=F(bound,den)
    print("t",t,"exact max b",B,"profiles",len(cols),"P >=",exact,
          "integer bound",-((-bound)//den), "EXCLUDED" if bound>-den else "open",
          flush=True)
for t in range(5,10):
    for B in range(2,t+1):
        run(t,B)
```
