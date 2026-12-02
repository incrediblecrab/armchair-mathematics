```python
from itertools import combinations
from math import comb
from fractions import Fraction as Q
from collections import defaultdict, Counter
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Arbitrary subfamilies of the four-layer, with no symmetry assumed of H.
# Sample a uniformly relabeled gadget consisting of a four-set and its five
# disjoint four-sets. Couple its law to an independently rooted s-set.
V=range(512)
pc=int.bit_count
L=[x for x in V if pc(x)==4]
C=31
G=[511^C]+[C^(1<<i) for i in range(5)]
Gset=set(G)
patterns=range(64)
def subsets(S):
    x=S
    while True:
        yield x
        if not x:break
        x=(x-1)&S

names=[]; eq=[];rhs=[]
def var(name):
    names.append(name);return len(names)-1
def equation(terms,r=0):
    a=defaultdict(Q)
    for j,w in terms:a[j]+=w
    eq.append(dict(a));rhs.append(Q(r))

# Gadget masses: center present or absent, and number of present leaves.
gm={(e,j):var(("g",e,j)) for e in range(2) for j in range(6)}
equation([(j,1) for j in gm.values()],1)
# The center and a uniformly chosen leaf are both uniform four-sets.
equation([(idx,5*e-j) for (e,j),idx in gm.items()])
Z={}
for s in range(5):
    tags=[("miss",r) for r in range(s+1)]+[("sh",0)]
    if s==4:tags.append(("t",0))
    for tag in tags:Z[s,tag]=var((s,tag))
    equation([(Z[s,t],1) for t in tags],1)
    for i in range(s+1):
        S=(1<<i)-1|(((1<<(s-i))-1)<<5)
        cells={u:{x for x in L if x&S==u} for u in subsets(S)}
        pm=defaultdict(list)
        for p in patterns:
            pm[p&1,pc((p>>1)&((1<<i)-1)),pc((p>>1)>>i)].append(p)
        row=defaultdict(list)
        for tag in tags:
            typ,r=tag
            if typ=="miss":
                flags=[x for x in subsets(S) if pc(x)==r]
            elif typ=="t":
                flags=[1<<k for k in range(9) if not S>>k&1]
            else:flags=[0]
            fm=defaultdict(list)
            for x in flags:fm[pc(x&C)].append(x)
            for a,xs in fm.items():
                col=[]
                x=xs[0]
                for h,pp in pm.items():
                    ok=False
                    for p in pp:
                        present={u for j,u in enumerate(G) if p>>j&1}
                        absent=Gset-present
                        if typ=="miss":
                            ok=not (cells[x]&present)
                        else:
                            ok=not any(cell<=absent for cell in cells.values())
                            if s==4 and ok:
                                if typ=="t":ok=((511^S)^x) not in present
                                else:ok=not any(u&S==0 for u in absent)
                        if ok:break
                    if ok:
                        j=var(("couple",s,i,tag,a,h))
                        col.append((j,1));row[h].append((j,1))
                equation(col+[(Z[s,tag],-Q(len(xs),len(flags)))])
        for h,pp in pm.items():
            e,j,k=h
            equation(row[h]+[(gm[e,j+k],-Q(len(pp),comb(5,j+k)))])
rr=[];cc=[];dd=[]
for i,a in enumerate(eq):
    for j,w in a.items():
        rr.append(i);cc.append(j);dd.append(float(w))
M=sparse.coo_matrix((dd,(rr,cc)),shape=(len(eq),len(names))).tocsr()
b=np.array(list(map(float,rhs)))
D=defaultdict(Q)
for s,w in enumerate((252,224,189,144,84)):
    for (ss,tag),j in Z.items():
        if ss==s and tag[0]!="miss":D[j]+=w*comb(9,s)
for (e,k),j in gm.items():D[j]-=252*126*e

# Homogenize every probability normalization to a variable scale and set t=1.
# The resulting minimum of D is a lower bound for the actual D/t.
scale=var("scale")
M=sparse.hstack((M,-b[:,None]),format="csr")
T=Z[4,("t",0)]
M=sparse.vstack((M,sparse.csr_matrix(([126.],([0],[T])),shape=(1,len(names)))),format="csr")
res=linprog([float(D[j]) for j in range(len(names))],A_eq=M,b_eq=np.r_[np.zeros(len(b)),1],
            bounds=(0,None),method="highs")
print("star coupling LP:",M.shape,res.message,flush=True)
if res.success:
    yy=[Q(float(x)).limit_denominator(10**7) for x in res.eqlin.marginals]
    lhs=defaultdict(Q)
    for a,r,y in zip(eq,rhs,yy):
        for j,w in a.items():lhs[j]+=w*y
        lhs[scale]-=r*y
    lhs[T]+=126*yy[-1]
    err=max(lhs[j]-D[j] for j in range(len(names)))
    print("dual objective",yy[-1],"max exact dual violation",err)
    print("certified" if err<=0 else "not certified")
    print("nonzero gadget masses at optimum (normalized):",
          [(h,str(Q(float(res.x[j]/res.x[scale])).limit_denominator(10**6)))
           for h,j in gm.items() if res.x[j]>1e-8])
elif res.status==3:
    # Diagnose the normalized relaxation in the unbounded case.
    c=[float(D[j]) for j in range(scale)]
    R=linprog(c,A_eq=M[:-1,:scale],b_eq=b,bounds=(0,None),method="highs")
    print("minimum D without t normalization",R.fun,
          "normalized gadget law",[(h,round(R.x[j],6)) for h,j in gm.items() if R.x[j]>1e-8])
```
