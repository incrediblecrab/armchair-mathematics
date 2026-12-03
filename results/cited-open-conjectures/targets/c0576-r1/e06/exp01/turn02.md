```python
from pathlib import Path
import sys, shutil
work = Path("/tmp/vamos_h6_s2ceyobv")
sys.path.insert(0,str(work))
from model import *
from collections import Counter
import time

# Couple the line-height and plane-height marginals. In particular a fractional
# large line cannot collect delta from a different branch of its pencil.
extra = r'''
def tighten(m):
    joint={}
    for l in L:
        for h in pencil[l]:
            q={}
            for j in m.y[l]:
                opts=[t for t in m.z[h] if t>=j and
                      t-j+sum(max(0,min(m.z[g])-j) for g in pencil[l] if g!=h)<=12-j]
                for t in opts:
                    v=len(m.lb)
                    m.lb.append(0); m.ub.append(1); m.integral.append(0)
                    q[j,t]=v
                m.row(add({q[j,t]:1 for t in opts},{m.y[l][j]:-1}),0,0)
            for t,i in m.z[h].items():
                m.row(add({v:1 for (j,s),v in q.items() if s==t},{i:-1}),0,0)
            joint[l,h]=q
        for j,i in m.y[l].items():
            m.row(add({m.dv[l][j]:1,i:j-12},
                      *({v:t-j for (s,t),v in joint[l,h].items() if s==j}
                        for h in pencil[l])),0,0)
            # Conditional cardinality cuts of the single-pencil knapsack.
            for d in range(2,7):
                weights={}
                for h in pencil[l]:
                    for (s,t),v in joint[l,h].items():
                        if s==j and t-j>=d: weights[v]=(t-j)//d
                if weights: m.row(add(weights,{i:-((12-j)//d)}),hi=0)
    # Condition the exact star and disjoint-edge packing rows on c_H=t.
    for h in H:
        packs=[[l for l in inside[h] if p&l] for p in P if p&h]
        packs += [[l,f] for l,f in combinations(inside[h],2) if not l&f]
        for t,i in m.z[h].items():
            for pack in packs:
                for d in range(1,4):
                    charges={}
                    for l in pack:
                        for (j,s),v in joint[l,h].items():
                            if s==t and j>=d: charges[v]=j//d
                    if charges: m.row(add(charges,{i:-(t//d)}),hi=0)
    return m

# The rational lower bound is valid for *all* feasible real variables.
# Float LP duals are used only to suggest integer row multipliers.
def certified_root(m,den=1000000):
    from scipy.sparse import vstack
    A,lo,hi=m.matrices()
    eq=lo==hi
    up=np.isfinite(hi)&~eq
    dn=np.isfinite(lo)&~eq
    U=vstack((A[up],-A[dn])).tocsr()
    rhs=np.r_[hi[up],-lo[dn]]
    obj=np.zeros(len(m.lb),dtype=int)
    for i,v in m.P.items(): obj[i]=v
    res=linprog(obj,A_ub=U,b_ub=rhs,A_eq=A[eq],b_eq=lo[eq],
                bounds=list(zip(m.lb,m.ub)),method='highs')
    if not res.success: return res.status,None
    lam=np.minimum(0,np.rint(den*res.ineqlin.marginals)).astype(np.int64)
    mu=np.rint(den*res.eqlin.marginals).astype(np.int64)
    # All involved matrix entries, bounds, and multipliers are integers.
    Ui=U.astype(np.int64); Ai=A[eq].astype(np.int64)
    red=den*obj-Ui.T@lam-Ai.T@mu
    low=np.asarray(m.lb,dtype=np.int64); high=np.asarray(m.ub,dtype=np.int64)
    # Check an absolute-sum bound before accepting any fixed-width product.
    assert max([0]+[abs(int(x)) for x in np.r_[lam,mu]])*max(
           1,int(abs(Ui).sum()),int(abs(Ai).sum()),int(abs(rhs).sum()),
           int(abs(lo[eq]).sum())) + den*max(abs(obj)) < 2**62
    value=(den*comb(11,3)+sum(int(x)*int(y) for x,y in zip(rhs,lam))
           +sum(int(x)*int(y) for x,y in zip(lo[eq],mu))
           +sum(int(x)*int(y) for x,y in zip(red,np.where(red>=0,low,high))))
    return res.status,(value,den)
'''
(work/"extra.py").write_text("from model import *\n"+extra)
from extra import tighten,certified_root
print("exact solver availability",[(s,shutil.which(s)) for s in ("c++","z3","scip","soplex","cadical")])
for B,u,T in [t for t in shards() if t[1]==6]:
    m=tighten(Model(B,u,T))
    st,bound=certified_root(m)
    print("B",name(B),"u",u,"size",len(m.lb),len(m.rows),"certified P lower bound",bound,flush=True)
for B,u,T in [t for t in shards() if t[1]==5 and t[0]==pairs[1]]:
    m=tighten(Model(B,u,T))
    st,bound=certified_root(m)
    print("B",name(B),"u",u,"T",name(T),"certified P lower bound",bound,flush=True)
```
