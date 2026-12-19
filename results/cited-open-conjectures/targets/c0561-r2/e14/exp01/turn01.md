```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="sperner43332-", dir=".")).resolve()
print("Workspace:", work, flush=True)
src = r'''
from itertools import product, permutations
from math import comb, prod
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
from collections import Counter

c = (4,3,3,3,2)
u = tuple(a//2 for a in c)
def box(b): return product(*(range(v+1) for v in b))
P = list(box(c))
N = len(P)
idx = {x:i for i,x in enumerate(P)}
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def coeff(s,x): return prod(C(a-2*q,k-q) for a,q,k in zip(c,s,x))
S = [s for s in box(u) if 2<=sum(s)<=6]
W = np.array([coeff((0,)*5,x) for x in P],dtype=np.int64)
V = np.array([[coeff(s,x) for x in P] for s in S],dtype=np.int64)
B = np.array([comb(15-2*sum(s),6-sum(s)) for s in S],dtype=np.int64)
rank = np.array(list(map(sum,P)))
assert all(np.array_equal(V[:,rank==k].sum(axis=1),B) for k in (6,9))
# y[v] bounds the sum of selected variables along every chain ending at v.
rr=[]; cc=[]; dd=[]; rows=0
for v,x in enumerate(P):
    preds=[idx[x[:j]+(a-1,)+x[j+1:]] for j,a in enumerate(x) if a]
    for h in preds or [None]:
        rr.extend([rows,rows]); cc.extend([v,N+v]); dd.extend([1,-1])
        if h is not None: rr.append(rows); cc.append(N+h); dd.append(1)
        rows+=1
A0=sparse.csr_matrix((dd,(rr,cc)),shape=(rows,2*N),dtype=np.int64)
AV=sparse.hstack([sparse.csr_matrix(V),sparse.csr_matrix(V.shape,dtype=np.int64)],format="csr")
obj=np.r_[W,np.zeros(N,dtype=np.int64)]
def lp(rmax=6):
    k=[i for i,s in enumerate(S) if sum(s)<=rmax]
    A=sparse.vstack([A0,AV[k]],format="csr")
    b=np.r_[np.zeros(rows,dtype=np.int64),B[k]]
    res=linprog(-obj,A_ub=A,b_ub=b,bounds=(0,1),method="highs")
    assert res.success,res.message
    # For 0<=z<=1, Az<=b, every nonnegative lambda gives this exact dual bound.
    den=10**6
    lam=np.maximum(0,np.rint(-res.ineqlin.marginals*den)).astype(np.int64)
    num=int(lam@b+np.maximum(den*obj-A.T@lam,0).sum())
    print("rmax",rmax,"certified integer upper bound",num//den,
          "dual numerator/denominator",(num,den),"LP objective",round(-res.fun,6),
          "fractional profiles",int(sum(1e-7<z<1-1e-7 for z in res.x[:N])),flush=True)
    print("positive contraction prices",[(S[j],int(v)) for j,v in zip(k,lam[rows:]) if v],flush=True)
    return res
def center_antichains(s):
    # Enumerate exactly, retaining only residuals with no shattered pair.
    ids=np.flatnonzero([all(q<=k<=a-q for q,k,a in zip(s,x,c)) for x in P])
    masks=[]; rem=tuple(a-2*q for a,q in zip(c,s))
    probes=[p for p in box(rem) if sum(p)==2]
    targets=[(1<<prod(a+1 for a in p))-1 for p in probes]
    for i in ids:
        z=tuple(k-q for k,q in zip(P[i],s))
        masks.append([sum(1<<j for j,t in enumerate(box(p))
                          if all(0<=a-b<=h-g for a,b,h,g in zip(z,t,rem,p))) for p in probes])
    bad=[]
    for i in ids:
        bad.append(sum(1<<j for j,k in enumerate(ids)
                       if all(a<=b for a,b in zip(P[i],P[k])) or all(a>=b for a,b in zip(P[i],P[k]))))
    out=[]
    def visit(av,f,m,w):
        out.append(f)
        while av:
            bit=av&-av; av^=bit; i=bit.bit_length()-1
            g=[a|b for a,b in zip(m,masks[i])]
            ww=w+coeff(s,P[ids[i]])
            if ww<=5 and all(a!=b for a,b in zip(g,targets)):
                visit(av&~bad[i],f+(int(ids[i]),),g,ww)
    visit((1<<len(ids))-1,(),[0]*len(probes),0)
    return ids,out
if __name__=="__main__":
    print("profiles",N,"seven-probe profiles",sum(rank==7),"contractions by r",dict(Counter(map(sum,S))),flush=True)
    for r in (5,6): lp(r)
    for s in S:
        if sum(s)==5:
            ids,opts=center_antichains(s)
            print("five-pair center",s,"profiles",len(ids),"admissible exact selections",len(opts),
                  "by profile count",dict(sorted(Counter(map(len,opts)).items())),flush=True)
'''
(work/"base.py").write_text(src)
exec(compile(src,"base.py","exec"))
```
