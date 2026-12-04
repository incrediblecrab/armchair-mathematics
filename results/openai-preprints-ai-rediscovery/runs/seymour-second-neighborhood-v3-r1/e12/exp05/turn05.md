```python
from itertools import combinations, product
from functools import reduce, lru_cache
from operator import or_
from fractions import Fraction
from math import gcd, lcm, prod
from collections import Counter
import time
import numpy as np
from scipy.optimize import linprog

# Cover the ENTIRE fixed-degree box containing turn 4's certificate, not
# just that choice of offset shapes. An unordered pair is varied by
# (a,b) -> (a+t,b-t); the pair orbits partition all oriented choices.
start=time.monotonic()
I=range(4); Z=range(6)
edges=list(combinations(I,2))
sizes=[(2,2),(2,2),(2,2),(1,1),(2,1),(1,1)]
pc=int.bit_count
def mk(xs): return reduce(or_,(1<<(s%6) for s in xs),0)
bits=[tuple(s for s in Z if a>>s&1) for a in range(64)]
rot=[[mk(s+t for s in bits[a]) for t in Z] for a in range(64)]
S=np.array([[mk(x+y for x in bits[a] for y in bits[b]) for b in range(64)] for a in range(64)])
pop=np.array(list(map(pc,range(64))))
canon=np.array([min(row) for row in rot])
def shapes(p,q):
    out=[]
    for a,b in product(range(64),repeat=2):
        if pc(a)!=p or pc(b)!=q or a & mk(-s for s in bits[b]): continue
        orb={(rot[a][t],rot[b][-t%6]) for t in Z}
        if (a,b)==min(orb): out.append((a,b,len(orb)))
    return np.array(out)
opts=[shapes(*s) for s in sizes]
print("pair orbit counts",[len(o) for o in opts],"box assignments",prod(int(o[:,2].sum()) for o in opts),flush=True)
cs=sorted(set(canon))
minunion=np.zeros((64,64,64),dtype=np.int8)
for a,b,c in product(cs,repeat=3):
    minunion[a,b,c]=min(pc(a|t|u) for t in rot[b] for u in rot[c])

def exact_vec(vals):
    v=[Fraction(float(x)).limit_denominator(100000) for x in vals]
    den=lcm(*(x.denominator for x in v))
    v=[int(x*den) for x in v]; g=reduce(gcd,v,0)
    assert g>0 and min(v)>=0
    return tuple(a//g for a in v)
cache=[[],[],[]]
stats=Counter()
def partition(H,keep,level):
    # H includes only inequalities Hx>0. Positivity x>0 is imposed via
    # scaling x>=1. Infeasibility certificate y>=0, y!=0, yH<=0.
    ans=np.zeros(len(H),bool)
    idx=np.flatnonzero(keep)
    def use(proof,idx):
        good,v=proof
        if good:
            val=np.zeros((len(idx),H.shape[1]),np.int32)
            for k,t in enumerate(v):
                if t: val+=t*H[idx,:,k].astype(np.int32)
            hit=(val>0).all(axis=1)
        else:
            val=np.zeros((len(idx),4),np.int32)
            for k,t in enumerate(v):
                if t: val+=t*H[idx,k,:].astype(np.int32)
            hit=(val<=0).all(axis=1)
        if good: ans[idx[hit]]=True
        return idx[~hit]
    for proof in cache[level]:
        if not len(idx): break
        idx=use(proof,idx)
    while len(idx):
        M=H[idx[0]].astype(int); m=len(M)
        r=linprog(np.ones(4),A_ub=-M,b_ub=-np.ones(m),bounds=(1,None),method='highs')
        if r.success:
            v=exact_vec(r.x)
            assert min(v)>0 and min(M@v)>0
            pf=True,v
        else:
            assert r.status==2
            y=linprog(np.ones(m),A_ub=np.vstack((M.T,-np.ones(m))),b_ub=[0]*4+[-1],
                      bounds=(0,None),method='highs')
            assert y.success
            v=exact_vec(y.x)
            assert max(np.array(v)@M)<=0
            pf=False,v
        assert sum(v)*max(1,int(np.abs(H).max()))<2**31
        cache[level].append(pf)
        last=len(idx); idx=use(pf,idx); assert len(idx)<last
    return ans

pairs=[(i,d) for i in I for d in I if i!=d]
rest=np.array(list(product(*(range(len(o)) for o in opts[1:]))),int)
tot=np.zeros((4,2),dtype=np.int64)
example=None
for h0 in range(len(opts[0])):
    T=np.column_stack((np.full(len(rest),h0),rest))
    n=len(T)
    A=np.zeros((n,4,4),dtype=np.int8); mult=np.ones(n,dtype=np.int64)
    for k,(i,j) in enumerate(edges):
        tmp=opts[k][T[:,k]]
        A[:,i,j]=tmp[:,0]; A[:,j,i]=tmp[:,1]; mult*=tmp[:,2]
    reachdiag=np.zeros((n,4),dtype=np.int8)
    ret={(i,j):S[A[:,i,j],A[:,j,i]].astype(np.int8) for i,j in pairs}
    for i,d in pairs: reachdiag[:,i]|=ret[i,d]
    Q=np.zeros((n,4,4),dtype=np.int8)
    for i in I:
        Q[:,i,i]=-pop[reachdiag[:,i]]
        for j in I:
            if i==j: continue
            k,l=[t for t in I if t not in (i,j)]
            Q[:,i,j]=2*pop[A[:,i,j]]-minunion[canon[A[:,i,j]],canon[S[A[:,i,k],A[:,k,j]]],
                                                 canon[S[A[:,i,l],A[:,l,j]]]]
    H1=np.zeros((n,12,4),dtype=np.int8); H2=H1.copy()
    for e,(i,d) in enumerate(pairs):
        ext=reduce(or_,[ret[i,k] for k in I if k not in (i,d)])
        old=ret[i,d]; a=A[:,i,d]; b=A[:,d,i]
        full=pop[old & ~ext]
        single=np.zeros(n,dtype=np.int8)
        for t in Z:
            rem=a & (63^(1<<t))
            np.maximum(single,pop[old & ~(S[rem,b]|ext)],out=single,casting='unsafe')
        # Cx>0 is necessary at *every* original strict x in an
        # offset-minimal strict template. Denominator 4 works for degree 1,2.
        H1[:,e,d]=4; H1[:,e,i]=-2*single
        H2[:,e,d]=4; H2[:,e,i]=-np.maximum(2*single, (4//(2*pop[a]))*full)
    masks=[np.ones(n,bool)]
    for level,H in enumerate([Q,np.concatenate((Q,H1),axis=1),np.concatenate((Q,H2),axis=1)]):
        masks.append(partition(H,masks[-1],level))
    for k,u in enumerate(masks):
        tot[k]+=[u.sum(),mult[u].sum()]
    u=np.flatnonzero(masks[2]&~masks[3])
    if len(u) and example is None:
        z=u[0]; example=A[z].tolist()
    print("first-pair shape",h0,"cumulative stages",tot.tolist(),"cert/witness cache",
          [len(c) for c in cache],"time",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>240: break
print("joint-only shape example",example,"stages: input, Qhi, +single return cuts, +joint return cuts")
```
