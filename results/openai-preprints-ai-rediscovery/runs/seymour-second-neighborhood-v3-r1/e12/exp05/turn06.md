```python
from itertools import combinations, product
from functools import reduce
from operator import or_
from fractions import Fraction
from math import lcm, prod
from collections import defaultdict
import time
import numpy as np
from scipy.optimize import linprog

start=time.monotonic()
I=range(4); Z=range(6)
edges=list(combinations(I,2))
sizes=[(2,2),(2,2),(2,2),(1,1),(2,1),(1,1)]
pc=int.bit_count
def mk(xs): return reduce(or_,(1<<(s%6) for s in xs),0)
bits=[tuple(s for s in Z if a>>s&1) for a in range(64)]
rot=[[mk(s+t for s in bits[a]) for t in Z] for a in range(64)]
S=np.array([[mk(x+y for x in bits[a] for y in bits[b]) for b in range(64)] for a in range(64)],dtype=np.int8)
pop=np.array(list(map(pc,range(64))),dtype=np.int8)
canon=np.array([min(row) for row in rot],dtype=np.int8)
def shapes(p,q):
    out=[]
    for a,b in product(range(64),repeat=2):
        if pc(a)!=p or pc(b)!=q or a & mk(-s for s in bits[b]): continue
        orb={(rot[a][t],rot[b][-t%6]) for t in Z}
        if (a,b)==min(orb): out.append((a,b,len(orb)))
    return np.array(out)
opts=[shapes(*s) for s in sizes]
print("pair shapes",[len(o) for o in opts],"assignments",prod(int(o[:,2].sum()) for o in opts),flush=True)
cs=sorted(set(map(int,canon)))
mn=np.zeros((64,64,64),dtype=np.int8); mx=mn.copy(); priv=mn.copy()
for a,b,c in product(cs,repeat=3):
    ext={t|u for t in rot[b] for u in rot[c]}
    nums=[pc(a|e) for e in ext]
    mn[a,b,c]=min(nums); mx[a,b,c]=max(nums)
    priv[a,b,c]=min(pc(a&~e) for e in ext)

cache=defaultdict(list)
def primitive(vals):
    v=[Fraction(float(x)).limit_denominator(100000) for x in vals]
    den=lcm(*(x.denominator for x in v))
    return np.array([int(x*den) for x in v],dtype=np.int64),den
def classify(H,rhs,idx,key,hom):
    # For hom, Mx>0, x>0. Otherwise Mx>=rhs, x>=0. Cache exact
    # witnesses or Farkas multipliers; no classification by solver status.
    kept=[]
    def use(proof,ind):
        good,v,den=proof
        if good:
            val=np.zeros((len(ind),H.shape[1]),np.int64)
            for j in np.flatnonzero(v):
                val+=int(v[j])*H[ind,:,j].astype(np.int64)
            hit=(val>0 if hom else val>=den*rhs).all(axis=1)
            kept.append(ind[hit])
        else:
            val=np.zeros((len(ind),4),np.int64)
            for j in np.flatnonzero(v):
                val+=int(v[j])*H[ind,j,:].astype(np.int64)
            hit=(val<=0).all(axis=1)
        return ind[~hit]
    for pf in cache[key]:
        if not len(idx): break
        idx=use(pf,idx)
    while len(idx):
        M=H[idx[0]].astype(np.int64); m=len(M)
        r=linprog(np.ones(4),A_ub=-M,b_ub=-rhs,bounds=(int(hom),None),method='highs')
        if r.success:
            v,den=primitive(r.x)
            assert min(v)>=0 and (not hom or min(v)>0)
            pf=True,v,den
        else:
            assert r.status==2
            y=linprog(np.ones(m),A_ub=np.vstack((M.T,-rhs)),b_ub=[0]*4+[-1],
                      bounds=(0,None),method='highs')
            assert y.success
            v,den=primitive(y.x)
            assert min(v)>=0 and sum(int(a)*int(b) for a,b in zip(v,rhs))>0
            pf=False,v,den
        assert sum(map(int,v))*16+den<2**62
        cache[key].append(pf)
        last=len(idx); idx=use(pf,idx); assert len(idx)<last
    return np.sort(np.concatenate(kept)) if kept else np.empty(0,dtype=int)

pairs=[(i,d) for i in I for d in I if i!=d]
rest=np.array(list(product(*(range(len(o)) for o in opts[1:]))),int)
total=np.zeros((6,2),dtype=np.int64); sample=None
for h0 in range(len(opts[0])):
    T=np.column_stack((np.full(len(rest),h0),rest))
    n=len(T); A=np.zeros((n,4,4),dtype=np.int8); mult=np.ones(n,dtype=np.int64)
    for k,(i,j) in enumerate(edges):
        tmp=opts[k][T[:,k]]
        A[:,i,j]=tmp[:,0]; A[:,j,i]=tmp[:,1]; mult*=tmp[:,2]
    reachdiag=np.zeros((n,4),dtype=np.int8)
    ret={(i,j):S[A[:,i,j],A[:,j,i]] for i,j in pairs}
    for i,d in pairs: reachdiag[:,i]|=ret[i,d]
    hi=np.zeros((n,4,4),dtype=np.int8); lo=hi.copy()
    for i in I:
        hi[:,i,i]=lo[:,i,i]=-pop[reachdiag[:,i]]
        for j in I:
            if i==j: continue
            k,l=[t for t in I if t not in (i,j)]
            at=(canon[A[:,i,j]],canon[S[A[:,i,k],A[:,k,j]]],canon[S[A[:,i,l],A[:,l,j]]])
            hi[:,i,j]=2*pop[A[:,i,j]]-mn[at]
            lo[:,i,j]=2*pop[A[:,i,j]]-mx[at]
    H1=np.zeros((n,12,4),dtype=np.int8); H2=H1.copy()
    for e,(i,d) in enumerate(pairs):
        ext=reduce(or_,[ret[i,k] for k in I if k not in (i,d)])
        old=ret[i,d]; a=A[:,i,d]; b=A[:,d,i]
        full=pop[old & ~ext]
        single=np.zeros(n,dtype=np.int8)
        for t in Z:
            rem=a & (63^(1<<t))
            np.maximum(single,pop[old & ~(S[rem,b]|ext)],out=single)
        H1[:,e,d]=4; H1[:,e,i]=-2*single
        H2[:,e,d]=4; H2[:,e,i]=-np.maximum(2*single,(4//(2*pop[a]))*full)
    stages=[np.arange(n)]
    for level,H in enumerate([hi,np.concatenate((hi,H1),axis=1),np.concatenate((hi,H2),axis=1)]):
        stages.append(classify(H,np.ones(H.shape[1],dtype=np.int64),stages[-1],level,True))
    # For survivors of the homogeneous tests, bound ALL b-target losses.
    # A mask is indexed by the ranks of the deleted bits in the edge's
    # representative; translate that mask with the pair in each completion.
    sub=stages[-1]; A0=A[sub]
    if len(sub):
        cutrows=[]; tails=[]; singleids=[]
        for i,d in pairs:
            a=A0[:,i,d]; degree=int(pop[a[0]])
            for h in range(1,1<<degree):
                rm=np.array([mk(t for j,t in enumerate(bits[int(x)]) if not (h>>j&1)) for x in range(64)],dtype=np.int8)[a]
                C=np.zeros((len(sub),4),dtype=np.int8)
                for l in I:
                    if l==i:
                        ext=reduce(or_,[ret[i,k][sub] for k in I if k not in (i,d)])
                        loss=pop[ret[i,d][sub]&~(S[rm,A0[:,d,i]]|ext)]
                    elif l==d:
                        k,t=[z for z in I if z not in (i,d)]
                        loss=priv[canon[a^rm],canon[S[A0[:,i,k],A0[:,k,d]]],canon[S[A0[:,i,t],A0[:,t,d]]]]
                    else:
                        t=next(z for z in I if z not in (i,d,l))
                        lost=S[a,A0[:,d,l]] & ~S[rm,A0[:,d,l]]
                        loss=priv[canon[lost],canon[A0[:,i,l]],canon[S[A0[:,i,t],A0[:,t,l]]]]
                    C[:,l]=-loss
                C[:,d]+=2*pc(h)
                if pc(h)==1: singleids.append(len(cutrows))
                cutrows.append(C); tails.append(i)
        C=np.stack(cutrows,axis=1)
        keep=np.arange(len(sub))
        for mode,ids in enumerate([singleids,list(range(len(tails)))]):
            M=np.concatenate([hi[sub],-lo[sub],C[:,ids,:]],axis=1)
            for k in I:
                if not len(keep): break
                unit=[int(i==k) for i in I]
                rhs=np.array(unit+[-x for x in unit]+[int(tails[e]==k) for e in ids],dtype=np.int64)
                keep=classify(M,rhs,keep,('inverse',mode,k),False)
            stages.append(sub[keep])
    else: stages.extend([sub,sub])
    for k,idx in enumerate(stages): total[k]+=[len(idx),mult[idx].sum()]
    if sample is None and len(stages[-1]): sample=T[stages[-1][0]].tolist()
    print("first shape",h0,"cumulative stages",total.tolist(),"sec",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>252: break
print("stages: all, Qhi strict, singleton returns, joint returns, inverse single all targets, inverse joint all targets")
print("first surviving shape IDs",sample,"cache sizes",{str(k):len(c) for k,c in cache.items()})
```
